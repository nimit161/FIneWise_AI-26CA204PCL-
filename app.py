"""
FinWise_AI
A comprehensive Flask application with multi-account, family management, and advanced features.
"""

import logging
import os
import secrets
import hashlib
import json
import hmac
import base64
from datetime import datetime, date, timedelta, timezone
from zoneinfo import ZoneInfo
import calendar
from functools import wraps
from flask import Flask, render_template, request, redirect, url_for, session, flash, jsonify, send_file, g, make_response, abort
from flask_cors import CORS
from flask_socketio import SocketIO, emit, join_room, leave_room
from sqlalchemy import func, and_, or_, nullslast
from werkzeug.security import generate_password_hash, check_password_hash
from werkzeug.utils import secure_filename
import requests
import re
import threading
from cryptography.fernet import Fernet
import io
import csv
import json
import time
import pyotp
import qrcode
import base64
import smtplib
from email.mime.text import MIMEText
from email.mime.multipart import MIMEMultipart


def _bootstrap_env_if_missing():
    """First run: copy .env.example → .env so live OTP vars can be filled in once."""
    import pathlib
    import shutil

    root = pathlib.Path(__file__).resolve().parent
    env_path, example = root / ".env", root / ".env.example"
    if not env_path.exists() and example.exists():
        shutil.copy(example, env_path)
        print(
            "[FinWise_AI] Created .env from .env.example.\n"
            "      Live email OTP: set SMTP_USER + SMTP_PASSWORD (Gmail App Password).\n"
            "      Dev SMS: leave SMS_PROVIDER=console (OTP still prints in the terminal)."
        )

if not os.environ.get("VERCEL"):
    _bootstrap_env_if_missing()
# _bootstrap_env_if_missing()

from config import Config
from models import (
    Base, User, Category, Transaction, BankAccount, ApprovalRequest,
    AuditLog, ChildLocationPing, UserSession, ExchangeRate, Notification, SavingGoal,
    AccountType, ApprovalStatus, TransactionStatus
)
from upi_service import (
    validate_upi_id,
    mask_upi_id,
    build_upi_deep_link,
    qr_png_bytes,
    SimulatedUpiProvider,
)
from payment_service import (
    PaymentService,
    INDIAN_BANKS_CHOICES,
    validate_ifsc,
    allocate_spft_vpa,
    suggest_expense_category_for_upi,
    indian_bank_form_sections,
)
from sms_otp import (
    validate_indian_mobile,
    mask_mobile,
    send_upi_link_sms,
    is_console_sms_mode,
)
from itsdangerous import URLSafeTimedSerializer
from otp_security import (
    OTP_TTL_MINUTES,
    MAX_OTP_ATTEMPTS,
    PRE_2FA_SESSION_MINUTES,
    LOGIN_OTP_RESEND_SECONDS,
    UPI_OTP_RESEND_SECONDS,
    generate_otp_code,
    hash_otp,
    verify_otp_hash,
)
from saving_goal_service import (
    refresh_active_goals_for_user,
    refresh_saving_goal,
    get_active_goal,
    progress_pct,
    pace_state_simple,
    reminder_payload,
    suggestion_daily,
    serialize_goal_for_api,
)

from database import db_session, engine
from db_utils import db_safe_session
from profile_picture_utils import delete_stored_profile_file, process_profile_upload


class SPFTFlask(Flask):
    """Every HTTP request runs inside db_safe_session so connections are always released."""

    def full_dispatch_request(self):
        with db_safe_session():
            return super().full_dispatch_request()


# Initialize Flask app
app = SPFTFlask(__name__)
app.config.from_object(Config)
PROFILE_UPLOAD_DIR = os.path.join(app.instance_path, 'uploads', 'profile_pics')
try:
    os.makedirs(PROFILE_UPLOAD_DIR, exist_ok=True)
except OSError:
    pass
CORS(app)
socketio = SocketIO(app, cors_allowed_origins="*", async_mode='threading')

# Optional: pool checkout/checkin logs (set SPFT_SQLALCHEMY_POOL_LOG=1 or run with debug)
if app.debug or os.environ.get('SPFT_SQLALCHEMY_POOL_LOG', '').lower() in ('1', 'true', 'yes'):
    logging.getLogger('sqlalchemy.pool').setLevel(logging.DEBUG)


@app.before_request
def _spft_cleanup_db_before_request():
    db_session.remove()


@app.teardown_request
def _spft_teardown_request_db(exception=None):
    """Extra safety net: always release the scoped session after each HTTP response."""
    db_session.remove()


@app.teardown_appcontext
def _spft_teardown_db_session(exception=None):
    """Backup: ensure connections return to the pool if anything left the session checked out."""
    db_session.remove()


def _sync_saving_goals_for_user(user_id):
    """Recompute net saved (income − expenses) for active saving goals after ledger changes."""
    if not user_id:
        return
    try:
        refresh_active_goals_for_user(db_session, int(user_id))
        db_session.commit()
    except Exception:
        db_session.rollback()


# Encryption key for sensitive data (in production, use environment variable)
ENCRYPTION_KEY = os.environ.get('ENCRYPTION_KEY', Fernet.generate_key().decode())
cipher_suite = Fernet(ENCRYPTION_KEY.encode() if isinstance(ENCRYPTION_KEY, str) else ENCRYPTION_KEY)

# Constants
# ₹ amounts below this go through for child accounts without parent approval.
CHILD_SPENDING_LIMIT = 2000  # Child UPI / manual: amounts >= this require parent approval (inclusive)
EXCHANGE_RATE_API_KEY = os.environ.get('EXCHANGE_RATE_API_KEY', 'demo_key')
EXCHANGE_RATE_API_URL = 'https://api.exchangerate-api.com/v4/latest/INR'
GOOGLE_MAPS_API_KEY = app.config.get('GOOGLE_MAPS_API_KEY', '') or os.environ.get('GOOGLE_MAPS_API_KEY', '')
UPI_WEBHOOK_SECRET = os.environ.get('UPI_WEBHOOK_SECRET', 'dev-upi-webhook-secret')
SMTP_SERVER = (os.environ.get('SMTP_SERVER') or 'smtp.gmail.com').strip()
SMTP_PORT = int((os.environ.get('SMTP_PORT') or '587').strip() or '587')
SMTP_USER = (os.environ.get('SMTP_USER') or '').strip()
SMTP_PASSWORD = (os.environ.get('SMTP_PASSWORD') or '').replace(' ', '').strip()
ADMIN_DEFAULT_EMAIL = (os.environ.get('SPFT_ADMIN_EMAIL') or 'admin@spft.com').strip().lower()
ADMIN_DEFAULT_PASSWORD = (os.environ.get('SPFT_ADMIN_PASSWORD') or 'admin123').strip()
ADMIN_ACTIVE_WINDOW_MINUTES = int((os.environ.get('SPFT_ADMIN_ACTIVE_WINDOW_MINUTES') or '30').strip() or '30')
LINKED_PARENT_LOGIN_MAP_RAW = (os.environ.get('SPFT_LINKED_PARENT_LOGIN_MAP') or '').strip()

DEFAULT_CATEGORIES_STANDARD = [
    {'name': 'Food', 'type': 'expense'},
    {'name': 'Transport', 'type': 'expense'},
    {'name': 'Shopping', 'type': 'expense'},
    {'name': 'Bills', 'type': 'expense'},
    {'name': 'Entertainment', 'type': 'expense'},
    {'name': 'Salary', 'type': 'income'},
    {'name': 'Freelance', 'type': 'income'},
    {'name': 'Other Income', 'type': 'income'},
]

DEFAULT_CATEGORIES_CHILD_MINOR = [
    {'name': 'Food', 'type': 'expense'},
    {'name': 'School Fees', 'type': 'expense'},
    {'name': 'Books & Stationery', 'type': 'expense'},
    {'name': 'Transport', 'type': 'expense'},
    {'name': 'Health & Medicine', 'type': 'expense'},
    {'name': 'Pocket Money Use', 'type': 'expense'},
    {'name': 'Sports & Activities', 'type': 'expense'},
    {'name': 'Entertainment', 'type': 'expense'},
]


def _default_categories_for_account_type(account_type):
    if account_type == AccountType.CHILD:
        return DEFAULT_CATEGORIES_CHILD_MINOR
    return DEFAULT_CATEGORIES_STANDARD

# Helper Functions

def _ist_tzinfo():
    try:
        return ZoneInfo('Asia/Kolkata')
    except Exception:
        return timezone(timedelta(hours=5, minutes=30))


def _ist_current_month_book_date_range():
    """Inclusive start, exclusive end on Transaction.date for the current IST calendar month (day 1…last)."""
    ist_now = datetime.now(_ist_tzinfo())
    y, m = ist_now.year, ist_now.month
    return _ist_calendar_month_range(y, m)


def _ist_calendar_month_range(year: int, month: int) -> tuple[date, date]:
    """IST calendar month: inclusive start date, exclusive end date for Transaction.date filters."""
    start = date(year, month, 1)
    end = date(year + 1, 1, 1) if month == 12 else date(year, month + 1, 1)
    return start, end


# Max book-date span (inclusive) for custom HTML transaction reports — keeps exports bounded.
_TRANSACTION_SHEET_MAX_RANGE_DAYS = 370


def format_transaction_timestamp_ist(dt) -> str:
    """Format recorded instant in Asia/Kolkata (DB datetimes are UTC, naive)."""
    if dt is None:
        return '—'
    try:
        ist = _ist_tzinfo()
        u = dt
        if getattr(u, 'tzinfo', None) is None:
            u = u.replace(tzinfo=timezone.utc)
        local = u.astimezone(ist)
        return local.strftime('%d-%m-%Y, %I:%M %p IST')
    except Exception:
        return '—'


@app.template_filter('spft_txn_ist')
def spft_txn_ist_filter(dt):
    return format_transaction_timestamp_ist(dt)


def format_transaction_time_only_ist(dt) -> str:
    """Clock time only in Asia/Kolkata (for history cells where book date is its own column)."""
    if dt is None:
        return '—'
    try:
        ist = _ist_tzinfo()
        u = dt
        if getattr(u, 'tzinfo', None) is None:
            u = u.replace(tzinfo=timezone.utc)
        local = u.astimezone(ist)
        return local.strftime('%I:%M %p IST')
    except Exception:
        return '—'


@app.template_filter('spft_txn_ist_time')
def spft_txn_ist_time_filter(dt):
    return format_transaction_time_only_ist(dt)


def greet_period_ist(now=None):
    """Greeting word for display after 'Good' using Indian Standard Time (Asia/Kolkata).

    Morning 05:00–11:59, Afternoon 12:00–16:59, Evening 17:00–20:59,
    Night 21:00–04:59 (late night and early pre-dawn, e.g. 01:11 → Night).
    """
    ist = _ist_tzinfo()
    if now is None:
        now = datetime.now(ist)
    elif now.tzinfo is None:
        now = now.replace(tzinfo=ist)
    else:
        now = now.astimezone(ist)
    h = now.hour
    if 5 <= h < 12:
        return 'Morning'
    if 12 <= h < 17:
        return 'Afternoon'
    if 17 <= h < 21:
        return 'Evening'
    return 'Night'


NICKNAME_MAX_LEN = 64


def validated_nickname_from_form(raw) -> tuple[str | None, str | None]:
    """Optional nickname for greetings. Returns (value_or_None, error_message_or_None)."""
    if raw is None:
        return None, None
    s = str(raw).strip()
    if not s:
        return None, None
    s = re.sub(r'[\x00-\x1f\x7f]', '', s).strip()
    if not s:
        return None, None
    if len(s) > NICKNAME_MAX_LEN:
        return None, f'Nickname must be at most {NICKNAME_MAX_LEN} characters.'
    return s, None


def _greeting_token_already_has_title(token: str) -> bool:
    """True if the first word looks like an existing honorific (avoid Mr. Mr. …)."""
    if not token or not str(token).strip():
        return False
    first = str(token).strip().split()[0].lower().rstrip('.')
    return first in ('mr', 'mrs', 'ms', 'mx', 'dr', 'prof')


def user_greeting_name(user) -> str:
    """Safe short name for UI greetings: nickname, else first name token, else email local part."""
    if not user:
        return 'there'
    nick = getattr(user, 'nickname', None)
    if nick and str(nick).strip():
        base = str(nick).strip()
    else:
        fn = (getattr(user, 'full_name', None) or '').strip()
        if fn:
            base = fn.split()[0]
        else:
            email = (getattr(user, 'email', None) or '').strip()
            if email and '@' in email:
                base = email.split('@', 1)[0]
            else:
                base = (email or 'there').strip() or 'there'
    try:
        if getattr(user, 'account_type', None) == AccountType.PARENT and base != 'there':
            g = normalize_user_gender(getattr(user, 'gender', None))
            if g == 'male' and not _greeting_token_already_has_title(base):
                return f'Mr. {base}'.strip()
            if g == 'female' and not _greeting_token_already_has_title(base):
                return f'Mrs. {base}'.strip()
    except Exception:
        pass
    return base


def user_avatar_initials(user) -> str:
    """
    Same 1–2 letter fallback for navbar + profile preview (no Mr./Mrs. — those are only on greeting_name).
    Priority: nickname → full_name → email local part.
    """
    if not user:
        return '?'
    nick = (getattr(user, 'nickname', None) or '').strip()
    if nick:
        base = nick
    else:
        fn = (getattr(user, 'full_name', None) or '').strip()
        if fn:
            base = fn
        else:
            em = (getattr(user, 'email', None) or '').strip()
            base = em.split('@', 1)[0] if em and '@' in em else (em or '?')
    parts = [p for p in str(base).split() if p]
    if len(parts) >= 2:
        return (parts[0][0] + parts[-1][0]).upper()
    if len(parts) == 1 and parts[0]:
        return parts[0][0].upper()
    return '?'


def normalize_user_gender(raw):
    """Map profile/register values to female | male | other | None."""
    if not raw:
        return None
    s = str(raw).strip().lower()
    if s in ('female', 'f', 'woman', 'girl'):
        return 'female'
    if s in ('male', 'm', 'man', 'boy'):
        return 'male'
    if s in ('other', 'nonbinary', 'non-binary', 'nb'):
        return 'other'
    return None


def _parent_prefixed_welcome_nickname(
    nickname: str | None, full_name: str, gender_norm: str | None
) -> str | None:
    """
    For new parent accounts: set profile/greeting nickname to 'Mr. …' or 'Mrs. …'
    when gender is male/female. Uses optional nickname, else first word of full name.
    """
    if gender_norm == 'male':
        prefix = 'Mr.'
    elif gender_norm == 'female':
        prefix = 'Mrs.'
    else:
        return nickname
    base = (nickname or '').strip()
    if not base:
        fn = (full_name or '').strip()
        base = fn.split()[0] if fn else ''
    if not base:
        return nickname
    if _greeting_token_already_has_title(base):
        return nickname if nickname else base
    titled = f'{prefix} {base}'.strip()
    if len(titled) > NICKNAME_MAX_LEN:
        titled = titled[:NICKNAME_MAX_LEN].rstrip()
    return titled


GREET_EMOJIS_IST = {
    'Morning': ['🌅', '☀️', '✨'],
    'Afternoon': ['😊', '☀️', '🌤️'],
    'Evening': ['🌆', '💜', '✨'],
    'Night': ['🌙', '💫', '⭐'],
}

LOVELY_GREET_BY_PERIOD = {
    'Morning': {
        'female': 'Hope your morning feels light and bright — your goals are cheering you on.',
        'male': 'Strong start to the day — steady steps build great habits.',
        'other': 'Good morning energy — your snapshot is ready whenever you are.',
        'neutral': 'A fresh morning in India — let us keep your money on track.',
    },
    'Afternoon': {
        'female': 'Afternoon glow — small wins add up; you are doing better than you think.',
        'male': 'Midday check-in — staying consistent is half the battle won.',
        'other': 'Afternoon calm — breathe, review, and celebrate tiny progress.',
        'neutral': 'Afternoon snapshot: you are staying organised — nice work.',
    },
    'Evening': {
        'female': 'Wind-down time — be proud of what you moved forward today.',
        'male': 'Evening recap — you showed up for your finances today.',
        'other': 'Evening warmth — you deserve a moment of "I handled that."',
        'neutral': 'Evening in — your finances, summarised with care.',
    },
    'Night': {
        'female': 'Late-night star — rest well soon; your numbers can wait till tomorrow.',
        'male': 'Still up? Grab rest when you can — tomorrow is clearer with sleep.',
        'other': 'Quiet hours — thanks for checking in; go easy on yourself.',
        'neutral': 'Night on the clock — thanks for trusting FinWise_AI today.',
    },
}


def resolve_lovely_greet_message(period, gender):
    row = LOVELY_GREET_BY_PERIOD.get(period) or LOVELY_GREET_BY_PERIOD['Morning']
    key = normalize_user_gender(gender) or 'neutral'
    if key not in row:
        key = 'neutral'
    return row.get(key) or row['neutral']


def parse_location_from_form(form):
    """Return (lat, lng, address) for map storage; lat/lng may be None."""
    lat_s = form.get('location_lat')
    lng_s = form.get('location_lng')
    addr = (form.get('location_address') or '').strip() or None
    if not lat_s or not lng_s:
        return None, None, addr
    try:
        return float(lat_s), float(lng_s), addr
    except (TypeError, ValueError):
        return None, None, addr


def send_email(to_email, subject, body):
    """Send email (OTP). Returns True only when delivered via SMTP; False if simulated or on failure."""
    try:
        if not SMTP_USER or not SMTP_PASSWORD:
            print(f"[EMAIL SIMULATION] To: {to_email}, Subject: {subject}\n{body}")
            return False

        msg = MIMEMultipart()
        msg['From'] = SMTP_USER
        msg['To'] = to_email
        msg['Subject'] = subject
        msg.attach(MIMEText(body, 'plain', 'utf-8'))

        server = smtplib.SMTP(SMTP_SERVER, SMTP_PORT, timeout=25)
        server.starttls()
        server.login(SMTP_USER, SMTP_PASSWORD)
        server.send_message(msg)
        server.quit()
        return True
    except Exception as e:
        print(f"Email error: {e}")
        return False

def generate_otp():
    """Legacy name — payment flows; use generate_otp_code from otp_security."""
    return generate_otp_code()


def _trust_serializer() -> URLSafeTimedSerializer:
    return URLSafeTimedSerializer(app.config['SECRET_KEY'], salt='spft-trust-device')


def trusted_device_user_id():
    token = request.cookies.get('spft_trust')
    if not token:
        return None
    try:
        data = _trust_serializer().loads(token, max_age=30 * 86400)
        return int(data['u'])
    except Exception:
        return None


def trusted_device_matches(user_id: int) -> bool:
    t = trusted_device_user_id()
    return t is not None and int(t) == int(user_id)


def _clear_user_login_otp(user: User):
    user.login_otp_hash = None
    user.login_otp_expires_at = None
    user.login_otp_attempts = 0


def issue_login_email_otp(user: User) -> tuple[str, bool]:
    """Issue login step-2 email OTP (hashed in DB). Returns plaintext for logs only, email_ok."""
    otp_code = generate_otp_code()
    user.login_otp_hash = hash_otp(otp_code)
    user.login_otp_expires_at = datetime.utcnow() + timedelta(minutes=OTP_TTL_MINUTES)
    user.login_otp_attempts = 0
    db_session.add(user)
    db_session.commit()
    subject = "Your OTP Verification Code"
    body = (
        f"Your FinWise_AI login verification code is: {otp_code}\n\n"
        f"This code expires in {OTP_TTL_MINUTES} minutes.\n"
        f"If you did not try to sign in, secure your account immediately.\n"
    )
    if SMTP_USER and SMTP_PASSWORD:
        email_ok = send_email(user.email, subject, body)
        if not email_ok:
            print(f"[LOGIN OTP] SMTP delivery failed. Dev code for {user.email}: {otp_code}")
    else:
        email_ok = False
        print(f"[LOGIN OTP] SMTP not configured. Code for {user.email}: {otp_code}")
    mob = user.upi_mobile_masked or 'N/A'
    print(f"[DEV MODE SMS OTP]: {otp_code} sent to {mob} (simulated — login 2FA email backup)")
    return otp_code, email_ok


def issue_upi_link_otp(user: User):
    """
    UPI VPA link OTP: hashed on user row, email + simulated SMS log.
    Returns (otp_code_plain_for_dev, email_configured).
    """
    otp_code = generate_otp_code()
    user.upi_link_otp_hash = hash_otp(otp_code)
    user.upi_link_otp_expires_at = datetime.utcnow() + timedelta(minutes=OTP_TTL_MINUTES)
    user.upi_link_otp_attempts = 0
    db_session.add(user)
    db_session.commit()

    subject = "Your OTP Verification Code"
    body = (
        f"Your FinWise_AI UPI linking verification code is: {otp_code}\n\n"
        f"This code expires in {OTP_TTL_MINUTES} minutes.\n"
        f"If you did not try to link a UPI ID, ignore this email.\n"
    )
    if SMTP_USER and SMTP_PASSWORD:
        email_configured = send_email(user.email, subject, body)
        if not email_configured:
            print(f"[UPI OTP] SMTP delivery failed. Code for {user.email}: {otp_code}")
    else:
        email_configured = False
        print(f"[UPI OTP] SMTP not configured. Code for {user.email}: {otp_code}")

    linked = decrypt_data(user.upi_mobile_encrypted)
    display_phone = user.upi_mobile_masked or '+91XXXXXXXXXX'
    print(f"[DEV MODE SMS OTP]: {otp_code} sent to {display_phone} (simulated)")

    if linked:
        try:
            send_upi_link_sms(linked, otp_code)
        except Exception as ex:
            print(f"[UPI OTP] SMS mirror to linked mobile failed: {ex}")
    return otp_code, email_configured


def deliver_upi_mobile_otp_multi(user: User, e164: str, otp_code: str) -> dict:
    """
    Real multi-channel delivery: SMS to the number being verified + email to account.
    Same OTP everywhere. Returns flags for UI / API.
    """
    has_smtp = bool(SMTP_USER and SMTP_PASSWORD)
    out = {
        "sms_network": False,
        "sms_console": False,
        "sms_error": "",
        "email_configured": has_smtp,
        "email_ok": False,
    }
    sms_ok, sms_err = send_upi_link_sms(e164, otp_code)
    if is_console_sms_mode():
        out["sms_console"] = True
    else:
        out["sms_network"] = bool(sms_ok)
        out["sms_error"] = (sms_err or "") if not sms_ok else ""

    tail = re.sub(r"\D", "", e164 or "")[-4:] if e164 else "****"
    body = (
        f"Your FinWise_AI verification code for your UPI-linked mobile (…{tail}) is: {otp_code}\n\n"
        f"This is the same code sent by SMS (when SMS is enabled). Valid {OTP_TTL_MINUTES} minutes.\n"
    )
    subject = "FinWise_AI — OTP (SMS + email)"
    if has_smtp:
        out["email_ok"] = send_email(user.email, subject, body)
    else:
        send_email(user.email, subject, body)
        out["email_ok"] = False
    return out


def issue_upi_mobile_sms(user: User, e164: str) -> tuple:
    """
    Store hashed OTP on user; deliver via SMS (network or console) and email.
    Returns (delivery_info: dict, otp_code: str).
    """
    otp_code = generate_otp_code()
    user.upi_mobile_otp_hash = hash_otp(otp_code)
    user.upi_mobile_otp_expires_at = datetime.utcnow() + timedelta(minutes=OTP_TTL_MINUTES)
    user.upi_mobile_otp_attempts = 0
    db_session.add(user)
    db_session.commit()
    print(f"[DEV MODE SMS OTP]: {otp_code} sent to {mask_mobile(e164)} (simulated)")
    info = deliver_upi_mobile_otp_multi(user, e164, otp_code)
    return info, otp_code


def encrypt_data(data):
    """Encrypt sensitive data"""
    if not data:
        return None
    return cipher_suite.encrypt(data.encode()).decode()

def decrypt_data(encrypted_data):
    """Decrypt sensitive data"""
    if not encrypted_data:
        return None
    try:
        return cipher_suite.decrypt(encrypted_data.encode()).decode()
    except:
        return None

def mask_account_number(account_number):
    """Mask account number: ****3241"""
    if not account_number or len(account_number) < 4:
        return "****"
    return "****" + account_number[-4:]


def _clear_upi_link_otp(user: User):
    user.upi_link_otp_hash = None
    user.upi_link_otp_expires_at = None
    user.upi_link_otp_attempts = 0


def _clear_upi_mobile_otp(user: User):
    user.upi_mobile_otp_hash = None
    user.upi_mobile_otp_expires_at = None
    user.upi_mobile_otp_attempts = 0


def verify_upi_link_otp_code(user: User, otp: str) -> tuple:
    """Returns (ok: bool, message: str). Mutates attempts / clears OTP on success."""
    otp = (otp or '').strip()
    if len(otp) != 6 or not otp.isdigit():
        return False, 'Enter the 6-digit code.'
    if not user.upi_link_otp_hash or not user.upi_link_otp_expires_at:
        return False, 'No active code. Save your UPI again or resend a code.'
    if datetime.utcnow() > user.upi_link_otp_expires_at:
        return False, 'OTP expired.'
    if (user.upi_link_otp_attempts or 0) >= MAX_OTP_ATTEMPTS:
        return False, 'Too many attempts. Request a new code.'
    if not verify_otp_hash(otp, user.upi_link_otp_hash):
        user.upi_link_otp_attempts = (user.upi_link_otp_attempts or 0) + 1
        db_session.commit()
        return False, 'Invalid OTP.'
    user.upi_verified = True
    _clear_upi_link_otp(user)
    db_session.add(user)
    db_session.commit()
    return True, ''


def verify_upi_mobile_otp_code(user: User, otp: str) -> tuple:
    otp = (otp or '').strip()
    if len(otp) != 6 or not otp.isdigit():
        return False, 'Enter the 6-digit code.'
    if not user.upi_mobile_otp_hash or not user.upi_mobile_otp_expires_at:
        return False, 'No active code. Start again from Link UPI.'
    if datetime.utcnow() > user.upi_mobile_otp_expires_at:
        return False, 'OTP expired.'
    if (user.upi_mobile_otp_attempts or 0) >= MAX_OTP_ATTEMPTS:
        return False, 'Too many attempts. Request a new SMS.'
    if not verify_otp_hash(otp, user.upi_mobile_otp_hash):
        user.upi_mobile_otp_attempts = (user.upi_mobile_otp_attempts or 0) + 1
        db_session.commit()
        return False, 'Invalid OTP.'
    user.upi_mobile_verified = True
    _clear_upi_mobile_otp(user)
    db_session.add(user)
    db_session.commit()
    return True, ''


def get_pending_2fa_user():
    """User mid-login when 2FA is required; validates session timeout."""
    uid = session.get('pre_2fa_uid')
    ts_raw = session.get('pre_2fa_ts')
    if not uid or not ts_raw:
        return None
    try:
        if isinstance(ts_raw, str):
            ts = datetime.fromisoformat(ts_raw)
        else:
            ts = ts_raw
        if datetime.utcnow() - ts > timedelta(minutes=PRE_2FA_SESSION_MINUTES):
            session.pop('pre_2fa_uid', None)
            session.pop('pre_2fa_ts', None)
            return None
    except Exception:
        return None
    user = db_session.query(User).filter_by(id=uid).first()
    if not user or not user.two_factor_enabled:
        return None
    return user


def finalize_login_session(
    user: User,
    email: str,
    remember_device: bool = False,
    welcome_message: str | None = None,
):
    """Create server session row, set Flask session, optional trusted device cookie."""
    _clear_user_login_otp(user)
    _was_first_login = user.last_login_at is None
    user.last_login_at = datetime.utcnow()
    if getattr(user, 'is_active', None) is False:
        user.is_active = True
    db_session.add(user)
    db_session.commit()

    session['user_id'] = user.id
    if _was_first_login:
        session['spft_ui_first_login_variant'] = True
    session['account_type'] = user.account_type.value
    session.pop('parent_view_parent_id', None)
    session.pop('parent_view_child_id', None)
    if is_admin_user(user):
        session['is_admin'] = True
        session['admin_user_id'] = user.id
    else:
        session.pop('is_admin', None)
        session.pop('admin_user_id', None)
    session.pop('pre_2fa_uid', None)
    session.pop('pre_2fa_ts', None)
    session_token = secrets.token_urlsafe(32)
    expires_at = datetime.utcnow() + timedelta(days=30)
    user_session = UserSession(
        user_id=user.id,
        session_token=session_token,
        expires_at=expires_at,
        ip_address=request.remote_addr,
        user_agent=request.headers.get('User-Agent'),
    )
    db_session.add(user_session)
    db_session.commit()
    log_audit(user.id, 'login', details=f'User logged in: {email}', request_obj=request)
    flash(welcome_message or f'Welcome back, {user_greeting_name(user)}!', 'success')
    resp = redirect(
        url_for('admin_dashboard') if is_admin_user(user) else url_for(home_endpoint_for_user(user))
    )
    if remember_device:
        token = _trust_serializer().dumps({'u': user.id})
        resp.set_cookie(
            'spft_trust',
            token,
            max_age=30 * 86400,
            httponly=True,
            samesite='Lax',
            secure=bool(request.is_secure),
        )
    return resp


def transaction_counts_toward_expense_totals(t: Transaction) -> bool:
    """Completed expenses; pending UPI confirmations excluded; failed UPI excluded."""
    if not t or not t.category or t.category.type != 'expense':
        return False
    if t.status != TransactionStatus.COMPLETED:
        return False
    if getattr(t, 'payment_method', None) == 'upi':
        st = getattr(t, 'upi_payment_status', None)
        if st == 'failed':
            return False
        if st == 'pending':
            return False
    return True


def transaction_counts_toward_income_totals(t: Transaction) -> bool:
    if not t or not t.category or t.category.type != 'income':
        return False
    if t.status != TransactionStatus.COMPLETED:
        return False
    if getattr(t, 'payment_method', None) == 'upi':
        st = getattr(t, 'upi_payment_status', None)
        if st in ('failed', 'pending'):
            return False
    return True


def _linked_parent_email_for_login_identity(identity_email: str) -> str | None:
    """
    Optional env mapping for dual-access login using one email.
    Format:
      SPFT_LINKED_PARENT_LOGIN_MAP="personal1@example.com:parent1@example.com,personal2@example.com:parent2@example.com"
    """
    raw = LINKED_PARENT_LOGIN_MAP_RAW
    identity = (identity_email or '').strip().lower()
    if not raw or not identity:
        return None
    for pair in raw.split(','):
        pair = pair.strip()
        if not pair or ':' not in pair:
            continue
        left, right = pair.split(':', 1)
        if left.strip().lower() == identity:
            parent_email = right.strip().lower()
            return parent_email or None
    return None


def resolve_login_target_user(email: str, password: str, account_access: str = 'personal') -> tuple[User | None, str | None]:
    """
    Resolve which account to sign into from login page.
    Returns (user, error_message).
    """
    identity_email = (email or '').strip().lower()
    mode = (account_access or 'personal').strip().lower()
    users_same_email = (
        db_session.query(User)
        .filter_by(email=identity_email)
        .order_by(User.id.asc())
        .all()
    )
    if not users_same_email:
        return None, 'Invalid email or password.'
    matching = [u for u in users_same_email if check_password_hash(u.password_hash, password)]
    if not matching:
        return None, 'Invalid email or password.'

    def _atype_value(u: User) -> str:
        at = getattr(u, 'account_type', None)
        try:
            return at.value if at is not None and hasattr(at, 'value') else str(at or '')
        except Exception:
            return str(at or '')

    parent_any = next((u for u in users_same_email if _atype_value(u) == AccountType.PARENT.value), None)
    individual_any = next((u for u in users_same_email if _atype_value(u) == AccountType.INDIVIDUAL.value), None)
    child_any = next((u for u in users_same_email if _atype_value(u) == AccountType.CHILD.value), None)

    if mode == 'parent':
        if parent_any:
            return parent_any, None

        # Backward-compatible fallback: env map where personal email links to parent email.
        parent_email = _linked_parent_email_for_login_identity(identity_email)
        if not parent_email:
            return None, 'No parent account found for this email.'
        parent_user = db_session.query(User).filter_by(email=parent_email).first()
        if not parent_user:
            return None, 'Linked parent account was not found.'
        if parent_user.account_type != AccountType.PARENT:
            return None, 'Linked account is not a parent profile.'
        if not check_password_hash(parent_user.password_hash, password):
            return None, 'Parent password does not match the entered password.'
        return parent_user, None

    # Default/personal mode: prefer individual profile for dual-email users.
    if individual_any:
        return individual_any, None
    if child_any:
        return child_any, None
    return matching[0], None


def child_needs_upi_parent_approval(user: User, amount: float) -> bool:
    """Child UPI: amounts ≥ ₹2000 require parent approval (inclusive)."""
    return (
        user.account_type == AccountType.CHILD and float(amount) >= float(CHILD_SPENDING_LIMIT)
    )


def get_or_create_upi_category(user_id: int) -> Category:
    cat = (
        db_session.query(Category)
        .filter_by(user_id=user_id, name="UPI Payment", type="expense")
        .first()
    )
    if cat:
        return cat
    cat = Category(name="UPI Payment", type="expense", user_id=user_id)
    db_session.add(cat)
    db_session.commit()
    return cat


def get_or_create_upi_receive_category(user_id: int) -> Category:
    cat = (
        db_session.query(Category)
        .filter_by(user_id=user_id, name="UPI Receive", type="income")
        .first()
    )
    if cat:
        return cat
    cat = Category(name="UPI Receive", type="income", user_id=user_id)
    db_session.add(cat)
    db_session.commit()
    return cat


def _banking_owner_user(user: User | None) -> User | None:
    """Child accounts use the linked parent's linked banks and UPI rails."""
    if not user:
        return None
    try:
        if getattr(user, "account_type", None) == AccountType.CHILD and getattr(user, "parent_id", None):
            parent = db_session.query(User).filter_by(id=int(user.parent_id)).first()
            if parent:
                return parent
    except Exception:
        pass
    return user


def _child_banking_read_only(user: User | None) -> bool:
    return bool(
        user
        and getattr(user, "account_type", None) == AccountType.CHILD
        and getattr(user, "parent_id", None)
    )


def _parent_primary_bank_for_child(user: User | None, owner: User | None) -> BankAccount | None:
    """Child sessions: only the banking owner's primary linked account (or single fallback if none flagged)."""
    if not user or not owner or not _child_banking_read_only(user):
        return None
    try:
        q = (
            db_session.query(BankAccount)
            .filter(BankAccount.user_id == owner.id, BankAccount.is_active.is_(True))
            .order_by(BankAccount.is_primary.desc(), BankAccount.id.asc())
        )
        primary = q.filter(BankAccount.is_primary.is_(True)).first()
        if primary:
            return primary
        return q.first()
    except Exception:
        return None


def _get_bank_account_for_active_user(bank_id: int | None, user: User) -> BankAccount | None:
    if not bank_id or not user:
        return None
    owner = _banking_owner_user(user)
    if not owner:
        return None
    try:
        bank = (
            db_session.query(BankAccount)
            .filter_by(id=int(bank_id), user_id=owner.id, is_active=True)
            .first()
        )
        if not bank:
            return None
        if _child_banking_read_only(user):
            allowed = _parent_primary_bank_for_child(user, owner)
            if not allowed or bank.id != allowed.id:
                return None
        return bank
    except Exception:
        return None


def _sync_parent_banking_links_into_child(parent: User, child: User) -> None:
    """Copy parent's verified UPI link + PIN to child (child uses parent's primary bank for UPI rails)."""
    if not parent or not child:
        return
    for attr in (
        "upi_id_encrypted",
        "upi_id_masked",
        "upi_verified",
        "upi_mobile_encrypted",
        "upi_mobile_masked",
        "upi_mobile_verified",
        "upi_pin_hash",
    ):
        setattr(child, attr, getattr(parent, attr, None))
    child.upi_link_otp_hash = None
    child.upi_link_otp_expires_at = None
    child.upi_link_otp_attempts = 0
    child.upi_mobile_otp_hash = None
    child.upi_mobile_otp_expires_at = None
    child.upi_mobile_otp_attempts = 0
    db_session.add(child)


def _push_parent_banking_to_linked_children(parent: User) -> None:
    """Re-copy parent UPI profile to all linked children (call after parent verifies or updates UPI)."""
    if not parent or getattr(parent, "account_type", None) != AccountType.PARENT:
        return
    try:
        kids = (
            db_session.query(User)
            .filter_by(parent_id=parent.id, account_type=AccountType.CHILD)
            .all()
            or []
        )
        for c in kids:
            _sync_parent_banking_links_into_child(parent, c)
        if kids:
            db_session.commit()
    except Exception:
        db_session.rollback()


def _apply_upi_bank_ledger(txn: Transaction, bank_account_id: int, payee_upi_raw: str) -> bool:
    """Debit sender's linked bank; credit internal @spft payee if registered. Returns False on insufficient funds."""
    try:
        txn_user = db_session.query(User).filter_by(id=txn.user_id).first()
        owner = _banking_owner_user(txn_user) if txn_user else None
        if not owner:
            return False
        bank = db_session.query(BankAccount).filter_by(
            id=int(bank_account_id), user_id=owner.id
        ).first()
        if not bank:
            return False
        if txn_user and _child_banking_read_only(txn_user):
            allowed = _parent_primary_bank_for_child(txn_user, owner)
            if not allowed or bank.id != allowed.id:
                return False
        svc = PaymentService(db_session)
        recv = svc.resolve_internal_payee_bank(payee_upi_raw)
        ok, _reason = svc.debit_credit(bank, float(txn.amount), recv)
        return ok
    except Exception:
        db_session.rollback()
        return False


def _user_active_bank_accounts(user: User):
    owner = _banking_owner_user(user)
    if not owner:
        return []
    try:
        if _child_banking_read_only(user):
            only = _parent_primary_bank_for_child(user, owner)
            return [only] if only else []
        return (
            db_session.query(BankAccount)
            .filter_by(user_id=owner.id, is_active=True)
            .order_by(BankAccount.is_primary.desc(), BankAccount.id)
            .all()
            or []
        )
    except Exception:
        return []


def create_user_notification(user_id: int, title: str, body: str = None, category: str = "system"):
    """Persist notification and push over WebSocket when possible."""
    try:
        note = Notification(user_id=user_id, title=title, body=body, category=category)
        db_session.add(note)
        db_session.commit()
        socketio.emit(
            "app_notification",
            {"title": title, "body": body or "", "category": category},
            room=f"user_{user_id}",
        )
    except Exception as e:
        db_session.rollback()
        print(f"Notification error: {e}")


def _txn_location_text(txn: Transaction | None) -> str:
    if not txn:
        return "Location unavailable"
    addr = (getattr(txn, "location_address", "") or "").strip()
    if addr:
        return addr
    lat = getattr(txn, "location_lat", None)
    lng = getattr(txn, "location_lng", None)
    if lat is not None and lng is not None:
        try:
            return f"{float(lat):.5f}, {float(lng):.5f}"
        except Exception:
            return f"{lat}, {lng}"
    return "Location unavailable"


def _txn_counterparty_text(txn: Transaction | None) -> str:
    if not txn:
        return "Not specified"
    receiver = (getattr(txn, "receiver_name", "") or "").strip()
    merchant = (getattr(txn, "merchant_name", "") or "").strip()
    upi_id = (getattr(txn, "upi_id", "") or "").strip()
    desc = (getattr(txn, "description", "") or "").strip()
    payment_method = (getattr(txn, "payment_method", "") or "").strip().lower()

    if payment_method == "upi":
        if receiver and upi_id:
            return f"{receiver} ({upi_id})"
        if receiver:
            return receiver
        if merchant and upi_id:
            return f"{merchant} ({upi_id})"
        if merchant:
            return merchant
        if upi_id:
            return upi_id
    if merchant:
        return merchant
    if receiver:
        return receiver
    if desc:
        return desc[:80]
    return "Not specified"


def notify_parent_for_child_transaction(child_user: User | None, txn: Transaction | None, stage: str = "recorded"):
    """
    Push live child-activity notifications to parent with payee/account-holder and location.
    stage: recorded | pending_approval
    """
    try:
        if (
            not child_user
            or child_user.account_type != AccountType.CHILD
            or not getattr(child_user, "parent_id", None)
            or not txn
        ):
            return

        amount = float(getattr(txn, "amount", 0) or 0)
        payment_method = (getattr(txn, "payment_method", "manual") or "manual").strip().lower()
        rail_label = "UPI" if payment_method == "upi" else "manual"
        child_label = (child_user.full_name or child_user.email or f"Child #{child_user.id}").strip()
        counterparty = _txn_counterparty_text(txn)
        location_text = _txn_location_text(txn)
        upi_status = (getattr(txn, "upi_payment_status", "") or "").strip().lower()
        upi_suffix = f" · UPI status: {upi_status}" if payment_method == "upi" and upi_status else ""

        if stage == "pending_approval":
            title = f"Child {rail_label} request"
            body = (
                f"{child_label} requested ₹{amount:.2f} via {rail_label}. "
                f"Account holder/payee: {counterparty}. "
                f"Location: {location_text}. Review this in Approvals.{upi_suffix}"
            )
            category = "approval"
        else:
            title = f"Child {rail_label} activity"
            body = (
                f"{child_label} recorded ₹{amount:.2f} via {rail_label}. "
                f"Account holder/payee: {counterparty}. "
                f"Location: {location_text}.{upi_suffix}"
            )
            category = "activity"

        create_user_notification(int(child_user.parent_id), title, body, category)
    except Exception as ex:
        print(f"Child parent-live notification error: {ex}")


def maybe_notify_budget_threshold(user_id: int, as_of_date: date | None = None):
    """
    Push a budget alert into notification center when the user reaches key thresholds.
    Sends at most one alert per threshold per month to avoid duplicate spam.
    """
    try:
        user = db_session.query(User).filter_by(id=int(user_id)).first()
        if not user:
            return
        budget_val = float(user.budget_monthly or 0)
        if budget_val <= 0:
            return

        d = as_of_date or date.today()
        month_start = d.replace(day=1)
        next_month_start = (month_start + timedelta(days=32)).replace(day=1)

        if user.account_type == AccountType.PARENT:
            child_ids = [c.id for c in (user.children or []) if c and getattr(c, "id", None)]
            scoped_user_ids = [user.id] + child_ids
        else:
            scoped_user_ids = [user.id]

        month_rows = (
            db_session.query(Transaction)
            .filter(
                Transaction.user_id.in_(scoped_user_ids),
                Transaction.date >= month_start,
                Transaction.date < next_month_start,
            )
            .all()
            or []
        )
        expense_total = sum(
            float(t.amount or 0)
            for t in month_rows
            if transaction_counts_toward_expense_totals(t)
        )
        use_pct = (expense_total / budget_val) * 100 if budget_val > 0 else 0

        threshold = 95 if use_pct >= 95 else (80 if use_pct >= 80 else None)
        if not threshold:
            return

        month_window_start = datetime(month_start.year, month_start.month, 1)
        month_window_end = datetime(next_month_start.year, next_month_start.month, 1)
        title = (
            "Budget alert: 95% reached"
            if threshold == 95
            else "Budget alert: 80% reached"
        )
        existing = (
            db_session.query(Notification)
            .filter(
                Notification.user_id == user.id,
                Notification.category == "budget",
                Notification.title == title,
                Notification.created_at >= month_window_start,
                Notification.created_at < month_window_end,
            )
            .first()
        )
        if existing:
            return

        if threshold == 95:
            body = (
                f"You have used about {int(round(use_pct))}% of your monthly budget "
                f"(₹{expense_total:.0f} / ₹{budget_val:.0f})."
            )
        else:
            body = (
                f"You are nearing your monthly budget limit at about {int(round(use_pct))}% "
                f"(₹{expense_total:.0f} / ₹{budget_val:.0f})."
            )
        create_user_notification(user.id, title, body, "budget")
    except Exception as ex:
        try:
            db_session.rollback()
        except Exception:
            pass
        print(f"Budget threshold notification error: {ex}")


def schedule_upi_confirmation(transaction_id: int, delay_seconds: float = 2.5):
    """
    Simulated PSP callback: marks UPI txn success after delay (threading).
    Replace with Celery task + real webhook consumer in production.
    """

    def _job():
        time.sleep(delay_seconds)
        with app.app_context():
            try:
                with db_safe_session():
                    txn = db_session.query(Transaction).filter_by(id=transaction_id).first()
                    if txn and txn.payment_method == "upi" and txn.upi_payment_status == "pending":
                        txn.upi_payment_status = "success"
                        db_session.add(txn)
                        db_session.commit()
                        create_user_notification(
                            txn.user_id,
                            "UPI payment confirmed",
                            f"₹{txn.amount:.2f} marked successful (simulated callback).",
                            "upi",
                        )
                        maybe_notify_budget_threshold(txn.user_id, txn.date)
                        try:
                            socketio.emit(
                                "upi_payment_update",
                                {"transaction_id": transaction_id, "status": "success"},
                                room=f"user_{txn.user_id}",
                            )
                        except Exception:
                            pass
            except Exception as ex:
                print(f"UPI confirm job error: {ex}")

    threading.Thread(target=_job, daemon=True).start()

def get_current_user():
    """Get current logged-in user"""
    user_id = session.get('user_id')
    if user_id:
        return db_session.query(User).filter_by(id=user_id).first()
    return None


def is_parent_child_view_mode() -> bool:
    parent_id = session.get('parent_view_parent_id')
    child_id = session.get('parent_view_child_id')
    current_id = session.get('user_id')
    return bool(parent_id and child_id and current_id and int(current_id) == int(child_id))


def get_nav_switch_target_for_user(user: User | None):
    """
    Navbar quick-switch target for dual-profile users (same email with parent+individual).
    Returns one target dict or None.
    """
    if not user or not getattr(user, 'email', None):
        return None
    rows = (
        db_session.query(User)
        .filter(User.email == user.email)
        .order_by(User.id.asc())
        .all()
    )
    if not rows or len(rows) < 2:
        return None
    parent = next((u for u in rows if u.account_type == AccountType.PARENT), None)
    individual = next((u for u in rows if u.account_type == AccountType.INDIVIDUAL), None)
    if not parent or not individual:
        return None
    if user.id == parent.id:
        return {'id': individual.id, 'label': 'Switch to Personal'}
    if user.id == individual.id:
        return {'id': parent.id, 'label': 'Switch to Parent'}
    return None

def login_required(f):
    """Decorator for routes that require login"""
    @wraps(f)
    def decorated_function(*args, **kwargs):
        if not session.get('user_id'):
            flash('Please login to access this page.', 'warning')
            return redirect(url_for('login'))
        return f(*args, **kwargs)
    return decorated_function

def parent_required(f):
    """Decorator for routes that require parent account"""
    @wraps(f)
    def decorated_function(*args, **kwargs):
        user = get_current_user()
        if not user or user.account_type != AccountType.PARENT:
            flash('This feature is only available for parent accounts.', 'error')
            return redirect(url_for('dashboard'))
        return f(*args, **kwargs)
    return decorated_function


def is_admin_user(user: User | None) -> bool:
    return bool(user and getattr(user, 'role', '') == 'admin')


def get_current_admin_user():
    uid = session.get('admin_user_id')
    if not uid:
        return None
    user = db_session.query(User).filter_by(id=uid).first()
    if not user or not is_admin_user(user):
        return None
    return user


def admin_required(f):
    @wraps(f)
    def wrapper(*args, **kwargs):
        if not session.get('is_admin'):
            return redirect(url_for('admin_login'))
        admin_user = get_current_admin_user()
        if not admin_user:
            session.pop('is_admin', None)
            session.pop('admin_user_id', None)
            flash('Admin session expired. Please sign in again.', 'warning')
            return redirect(url_for('admin_login'))
        g.admin_user = admin_user
        return f(*args, **kwargs)

    return wrapper


def _delete_child_account_for_parent(parent_user: User, child_id: int) -> tuple[bool, str]:
    """Permanently delete a child user linked to this parent (DB + FK cleanup)."""
    child = (
        db_session.query(User)
        .filter_by(id=child_id, parent_id=parent_user.id)
        .first()
    )
    if not child:
        return False, 'Child account not found.'
    if child.account_type != AccountType.CHILD:
        return False, 'That account is not a child profile.'
    try:
        db_session.query(ApprovalRequest).filter_by(child_id=child.id).delete(
            synchronize_session=False
        )
        db_session.query(ChildLocationPing).filter_by(user_id=child.id).delete(
            synchronize_session=False
        )
        db_session.query(Transaction).filter(
            Transaction.counterparty_user_id == child.id
        ).update({Transaction.counterparty_user_id: None}, synchronize_session=False)
        db_session.delete(child)
        db_session.commit()
    except Exception:
        db_session.rollback()
        return False, 'Could not remove this child account. Please try again.'
    return True, ''


def log_audit(user_id, action, resource_type=None, resource_id=None, details=None, request_obj=None):
    """Log audit trail"""
    log = AuditLog(
        user_id=user_id,
        action=action,
        resource_type=resource_type,
        resource_id=resource_id,
        details=details,
        ip_address=request_obj.remote_addr if request_obj else None,
        user_agent=request_obj.headers.get('User-Agent') if request_obj else None
    )
    db_session.add(log)
    db_session.commit()


def _prune_child_audit_logs_older_than_hours(
    hours: int = 24,
    child_user_id: int | None = None,
    parent_user_id: int | None = None,
) -> int:
    """Delete audit_logs for child account(s) with created_at older than cutoff (UTC)."""
    cutoff = datetime.utcnow() - timedelta(hours=max(1, int(hours)))
    try:
        ids: list[int] = []
        if child_user_id is not None:
            u = db_session.query(User).filter(User.id == int(child_user_id)).first()
            if u and u.account_type == AccountType.CHILD:
                if parent_user_id is not None and u.parent_id != int(parent_user_id):
                    return 0
                ids = [u.id]
        elif parent_user_id is not None:
            ids = [
                row[0]
                for row in db_session.query(User.id).filter(
                    User.parent_id == int(parent_user_id),
                    User.account_type == AccountType.CHILD,
                )
            ]
        if not ids:
            return 0
        n = (
            db_session.query(AuditLog)
            .filter(AuditLog.user_id.in_(ids), AuditLog.created_at < cutoff)
            .delete(synchronize_session=False)
        )
        db_session.commit()
        return int(n or 0)
    except Exception:
        db_session.rollback()
        return 0


def _ensure_default_admin_account() -> None:
    """One-time bootstrap: ensure a secure admin account exists."""
    try:
        admin = db_session.query(User).filter_by(email=ADMIN_DEFAULT_EMAIL).first()
        if not admin:
            admin = User(
                email=ADMIN_DEFAULT_EMAIL,
                password_hash=generate_password_hash(ADMIN_DEFAULT_PASSWORD),
                full_name='System Administrator',
                account_type=AccountType.PARENT,
                role='admin',
                is_active=True,
            )
            db_session.add(admin)
            db_session.commit()
            return
        changed = False
        if getattr(admin, 'role', None) != 'admin':
            admin.role = 'admin'
            changed = True
        if getattr(admin, 'is_active', True) is False:
            admin.is_active = True
            changed = True
        if changed:
            db_session.add(admin)
            db_session.commit()
    except Exception:
        db_session.rollback()


def get_exchange_rate(base_currency, target_currency):
    """Get exchange rate from API or cache"""
    if base_currency == target_currency:
        return 1.0
    
    # Check cache first
    cached = db_session.query(ExchangeRate).filter_by(
        base_currency=base_currency,
        target_currency=target_currency
    ).order_by(ExchangeRate.fetched_at.desc()).first()
    
    # If cached and less than 1 hour old, use it
    if cached and (datetime.utcnow() - cached.fetched_at).total_seconds() < 3600:
        return cached.rate
    
    # Fetch from API
    try:
        response = requests.get(EXCHANGE_RATE_API_URL, timeout=5)
        if response.status_code == 200:
            data = response.json()
            rates = data.get('rates', {})
            
            if base_currency == 'INR':
                rate = rates.get(target_currency, 1.0)
            else:
                # Convert through INR
                base_to_inr = 1 / rates.get(base_currency, 1.0)
                inr_to_target = rates.get(target_currency, 1.0)
                rate = base_to_inr * inr_to_target
            
            # Cache the rate
            db_session.query(ExchangeRate).filter_by(
                base_currency=base_currency,
                target_currency=target_currency
            ).delete()
            
            exchange_rate = ExchangeRate(
                base_currency=base_currency,
                target_currency=target_currency,
                rate=rate
            )
            db_session.add(exchange_rate)
            db_session.commit()
            
            return rate
    except Exception as e:
        print(f"Error fetching exchange rate: {e}")
        # Return cached rate if available, else 1.0
        if cached:
            return cached.rate
    
    return 1.0

def convert_currency(amount, from_currency, to_currency):
    """Convert amount from one currency to another"""
    if from_currency == to_currency:
        return amount
    rate = get_exchange_rate(from_currency, to_currency)
    return amount * rate

def check_spending_limit(user, amount):
    """Child manual expenses: amounts ≥ ₹2000 require parent approval (matches UPI rule)."""
    if user.account_type == AccountType.CHILD and float(amount) >= float(CHILD_SPENDING_LIMIT):
        return (
            False,
            f"Amounts of ₹{CHILD_SPENDING_LIMIT:,} or more require parent approval.",
        )
    return True, None


def home_endpoint_for_user(user: User | None) -> str:
    """Post-login home route: individuals use the dedicated personal dashboard."""
    if user and is_admin_user(user):
        return "admin_dashboard"
    if user and getattr(user, "account_type", None) == AccountType.INDIVIDUAL:
        return "individual_dashboard"
    return "dashboard"


def redirect_to_user_home(user: User | None = None):
    u = user or get_current_user()
    return redirect(url_for(home_endpoint_for_user(u)))


_ensure_default_admin_account()


def _admin_public_stats_aggregates():
    """
    Headline totals aligned with the admin dashboard (excludes synthetic @test.local users).
    Used by the guest landing "Platform activity" strip and admin_dashboard().
    """
    total_users = db_session.query(User).filter(~User.email.like('%@test.local')).count() or 0
    total_transactions = (
        db_session.query(Transaction)
        .join(User, User.id == Transaction.user_id)
        .filter(~User.email.like('%@test.local'))
        .count()
        or 0
    )
    active_saving_goals = (
        db_session.query(func.count(SavingGoal.id))
        .join(User, User.id == SavingGoal.user_id)
        .filter(~User.email.like('%@test.local'))
        .filter(SavingGoal.status == 'active')
        .scalar()
        or 0
    )
    return total_users, total_transactions, int(active_saving_goals)


def _landing_public_stats():
    """Real aggregates for the guest landing page — same logic as admin dashboard headline stats."""
    try:
        tu, tt, ag = _admin_public_stats_aggregates()
    except Exception:
        logging.exception('landing_public_stats')
        tu, tt, ag = 0, 0, 0
    tc, mc, gc = int(tt), int(tu), int(ag)
    return {
        'transaction_count': tc,
        'transaction_count_display': f'{tc:,}',
        'member_count': mc,
        'member_count_display': f'{mc:,}',
        'active_saving_goals': gc,
        'active_saving_goals_display': f'{gc:,}',
    }


# Routes

@app.route('/')
def index():
    """Home page — signed-in users go to their dashboard; guests see the marketing landing."""
    if session.get('user_id'):
        u = get_current_user()
        return redirect(url_for(home_endpoint_for_user(u)))
    return render_template('landing.html', landing_stats=_landing_public_stats())


def _feedback_log_path():
    """Append-only JSONL log under Flask instance folder."""
    try:
        os.makedirs(app.instance_path, exist_ok=True)
    except OSError:
        pass
    return os.path.join(app.instance_path, 'user_feedback.jsonl')


def _append_user_feedback(
    name: str,
    email: str,
    rating: int,
    message: str,
    topic: str = '',
    contact_ok: bool = False,
) -> None:
    path = _feedback_log_path()
    rec = {
        'ts': datetime.now(timezone.utc).isoformat(),
        'name': name,
        'email': email,
        'rating': rating,
        'message': message,
        'topic': topic or 'unspecified',
        'contact_ok': bool(contact_ok),
    }
    with open(path, 'a', encoding='utf-8') as fh:
        fh.write(json.dumps(rec, ensure_ascii=False) + '\n')


def _feedback_resolution_path():
    try:
        os.makedirs(app.instance_path, exist_ok=True)
    except OSError:
        pass
    return os.path.join(app.instance_path, 'feedback_resolved.json')


def _feedback_reply_path():
    try:
        os.makedirs(app.instance_path, exist_ok=True)
    except OSError:
        pass
    return os.path.join(app.instance_path, 'feedback_replies.json')


def _load_resolved_feedback_ids() -> set[str]:
    path = _feedback_resolution_path()
    try:
        with open(path, 'r', encoding='utf-8') as fh:
            data = json.load(fh)
        if isinstance(data, list):
            return {str(x) for x in data}
    except Exception:
        pass
    return set()


def _load_feedback_replies() -> dict[str, dict]:
    path = _feedback_reply_path()
    try:
        with open(path, 'r', encoding='utf-8') as fh:
            data = json.load(fh)
        if isinstance(data, dict):
            return {str(k): (v if isinstance(v, dict) else {}) for k, v in data.items()}
    except Exception:
        pass
    return {}


def _save_resolved_feedback_ids(ids: set[str]) -> None:
    path = _feedback_resolution_path()
    with open(path, 'w', encoding='utf-8') as fh:
        json.dump(sorted(ids), fh, ensure_ascii=False, indent=2)


def _save_feedback_replies(replies: dict[str, dict]) -> None:
    path = _feedback_reply_path()
    with open(path, 'w', encoding='utf-8') as fh:
        json.dump(replies, fh, ensure_ascii=False, indent=2)


def _read_feedback_rows(limit: int | None = None) -> list[dict]:
    path = _feedback_log_path()
    rows = []
    try:
        with open(path, 'r', encoding='utf-8') as fh:
            for line in fh:
                line = line.strip()
                if not line:
                    continue
                try:
                    rows.append(json.loads(line))
                except json.JSONDecodeError:
                    continue
    except OSError:
        return []
    resolved = _load_resolved_feedback_ids()
    replies = _load_feedback_replies()
    out = []
    for r in rows:
        key = hashlib.sha1(
            (
                (r.get('ts') or '')
                + '|'
                + (r.get('email') or '')
                + '|'
                + (r.get('message') or '')
            ).encode('utf-8')
        ).hexdigest()
        rec = dict(r)
        rec['id'] = key
        rec['resolved'] = key in resolved
        reply_meta = replies.get(key) or {}
        rec['replied'] = bool(reply_meta)
        rec['reply_at'] = reply_meta.get('reply_at')
        rec['reply_message_preview'] = (reply_meta.get('reply_message') or '')[:120]
        raw_ts = str(rec.get('ts') or '').strip()
        rec['ts_display'] = raw_ts
        try:
            ts_dt = datetime.fromisoformat(raw_ts.replace('Z', '+00:00'))
            if ts_dt.tzinfo is None:
                ts_dt = ts_dt.replace(tzinfo=timezone.utc)
            rec['ts_display'] = ts_dt.astimezone(_ist_tzinfo()).strftime('%Y-%m-%d %H:%M:%S IST')
        except Exception:
            pass
        out.append(rec)
    out.sort(key=lambda x: x.get('ts') or '', reverse=True)
    if limit and limit > 0:
        return out[:limit]
    return out


def _read_real_feedback_rows(limit: int | None = None) -> list[dict]:
    """
    Admin-facing feedback stream:
    include real, non-test feedback submissions (registered users or guests).
    """
    all_rows = _read_feedback_rows(limit=None)
    if not all_rows:
        return []
    filtered = []
    for rec in all_rows:
        email = str(rec.get('email') or '').strip().lower()
        message = str(rec.get('message') or '').strip()
        if not email or '@' not in email:
            continue
        # Keep true user feedback, exclude common demo/test artifacts.
        if email.endswith('@test.local'):
            continue
        if email.endswith('@example.com') or email.endswith('@example.org'):
            continue
        if email in {'tester@example.com', 'test@example.com'}:
            continue
        if len(message) < 4:
            continue
        filtered.append(rec)
    if isinstance(limit, int) and limit > 0:
        return filtered[:limit]
    return filtered


@app.route('/feedback', methods=['GET', 'POST'])
def feedback():
    """Collect user feedback (stored locally as JSON lines)."""
    if request.method == 'POST':
        name = (request.form.get('name') or '').strip()[:120]
        email = (request.form.get('email') or '').strip().lower()[:200]
        raw_rating = (request.form.get('rating') or '').strip()
        message = (request.form.get('message') or '').strip()[:4000]
        topic_raw = (request.form.get('topic') or '').strip().lower()[:40]
        allowed_topics = {'bug', 'feature', 'ux', 'content', 'praise', 'other'}
        topic = topic_raw if topic_raw in allowed_topics else ''
        contact_ok = request.form.get('contact_ok') in ('1', 'on', 'true', 'yes')
        try:
            rating = int(raw_rating)
        except (TypeError, ValueError):
            rating = 0
        if not email or '@' not in email or len(email) < 5:
            flash('Please enter a valid email address.', 'danger')
            return render_template('feedback.html', form=request.form)
        if rating < 1 or rating > 5:
            flash('Please select a rating from 1 to 5 stars.', 'danger')
            return render_template('feedback.html', form=request.form)
        if len(message) < 4:
            flash('Please enter a short message (at least a few characters).', 'danger')
            return render_template('feedback.html', form=request.form)
        try:
            _append_user_feedback(name or 'Anonymous', email, rating, message, topic, contact_ok)
        except OSError:
            flash('Could not save your feedback right now. Please try again later.', 'danger')
            return render_template('feedback.html', form=request.form)
        flash('✅ Thank you for your feedback!', 'success')
        return redirect(url_for('feedback'))
    return render_template('feedback.html')


@app.route('/support')
def support():
    """Customer support — contact, FAQ, live help teaser."""
    return render_template('support.html')


@app.route('/about')
def about():
    """About FinWise_AI — mission, vision, product story."""
    return render_template('about.html', child_spending_limit_inr=int(CHILD_SPENDING_LIMIT))


@app.route('/download')
def download():
    """Mobile app download information (store listings coming soon)."""
    return render_template('download.html')


@app.route('/login', methods=['GET', 'POST'])
def login():
    """User login — password first; 2FA continues at /login/2fa."""
    if session.get('user_id'):
        u = get_current_user()
        return redirect(url_for(home_endpoint_for_user(u)))
    if request.method == 'POST':
        email = request.form.get('email', '').strip().lower()
        password = request.form.get('password', '')
        account_access = (request.form.get('account_access') or 'personal').strip().lower()

        user, err = resolve_login_target_user(email, password, account_access)
        if err or not user:
            flash(err or 'Invalid email or password.', 'error')
            return render_template('auth_login.html')

        if user.two_factor_enabled and not trusted_device_matches(user.id):
            session['pre_2fa_uid'] = user.id
            session['pre_2fa_ts'] = datetime.utcnow().isoformat()
            flash('Complete two-factor verification to continue.', 'info')
            return redirect(url_for('login_two_factor'))

        return finalize_login_session(user, email, remember_device=False)

    return render_template('auth_login.html')


@app.route('/login/2fa', methods=['GET', 'POST'])
def login_two_factor():
    """Second factor: Google Authenticator (TOTP) or email OTP."""
    if session.get('user_id'):
        u = get_current_user()
        return redirect(url_for(home_endpoint_for_user(u)))
    user = get_pending_2fa_user()
    if not user:
        flash('Please sign in with email and password first.', 'warning')
        return redirect(url_for('login'))

    if request.method == 'POST':
        method = (request.form.get('auth_method') or 'totp').strip().lower()
        code = (request.form.get('code') or '').strip().replace(' ', '')
        remember = request.form.get('trust_device') == 'on'

        if method == 'totp':
            if not user.two_factor_secret:
                flash('Authenticator is not set up for this account. Use email code.', 'warning')
                return redirect(url_for('login_two_factor'))
            totp = pyotp.TOTP(user.two_factor_secret)
            if not totp.verify(code, valid_window=1):
                flash('Invalid authenticator code.', 'error')
                return redirect(url_for('login_two_factor'))
            return finalize_login_session(user, user.email, remember_device=remember)

        if method == 'email':
            if len(code) != 6 or not code.isdigit():
                flash('Enter the 6-digit code from your email.', 'error')
                return redirect(url_for('login_two_factor'))
            if not user.login_otp_hash or not user.login_otp_expires_at:
                flash('Request an email code first.', 'warning')
                return redirect(url_for('login_two_factor'))
            if datetime.utcnow() > user.login_otp_expires_at:
                flash('OTP expired.', 'error')
                _clear_user_login_otp(user)
                db_session.commit()
                return redirect(url_for('login_two_factor'))
            if (user.login_otp_attempts or 0) >= MAX_OTP_ATTEMPTS:
                flash('Too many attempts. Request a new email code.', 'error')
                return redirect(url_for('login_two_factor'))
            if not verify_otp_hash(code, user.login_otp_hash):
                user.login_otp_attempts = (user.login_otp_attempts or 0) + 1
                db_session.commit()
                flash('Invalid OTP.', 'error')
                return redirect(url_for('login_two_factor'))
            return finalize_login_session(user, user.email, remember_device=remember)

        flash('Choose a valid verification method.', 'error')
        return redirect(url_for('login_two_factor'))

    db_session.refresh(user)
    return render_template(
        'auth_twofactor.html',
        user_email=user.email,
        has_totp=bool(user.two_factor_secret),
        otp_expires_iso=user.login_otp_expires_at.isoformat() if user.login_otp_expires_at else None,
    )


@app.route('/send_otp', methods=['POST'])
def send_otp():
    """Issue or resend login email OTP during /login/2fa (JSON)."""
    user = get_pending_2fa_user()
    if not user:
        return jsonify(ok=False, error='Session expired. Sign in again.'), 401
    now = time.time()
    last = session.get('login_otp_last_sent')
    if last is not None and (now - float(last)) < LOGIN_OTP_RESEND_SECONDS:
        wait = max(1, int(LOGIN_OTP_RESEND_SECONDS - (now - float(last))))
        return jsonify(ok=False, error=f'Wait {wait}s before resending.', cooldown=wait), 429
    _, email_ok = issue_login_email_otp(user)
    session['login_otp_last_sent'] = now
    db_session.refresh(user)
    return jsonify(
        ok=True,
        email_sent=email_ok,
        expires_at=user.login_otp_expires_at.isoformat() if user.login_otp_expires_at else None,
        message='OTP sent successfully' if email_ok else 'OTP generated — check server logs (configure SMTP for email).',
    )

@app.route('/verify_2fa', methods=['POST'])
@app.route('/verify_otp', methods=['POST'])
def verify_2fa_submit():
    """Form POST alias for second factor (same handler as /login/2fa)."""
    if session.get('user_id'):
        u = get_current_user()
        return redirect(url_for(home_endpoint_for_user(u)))
    return login_two_factor()


@app.route('/enable_2fa', methods=['GET'])
@login_required
def enable_2fa_redirect():
    return redirect(url_for('security_2fa'))


@app.route('/register', methods=['GET', 'POST'])
def register():
    """User registration"""
    if request.method == 'POST':
        email = request.form.get('email', '').strip().lower()
        password = request.form.get('password', '')
        full_name = request.form.get('full_name', '').strip()
        nickname, nick_err = validated_nickname_from_form(request.form.get('nickname'))
        if nick_err:
            flash(nick_err, 'error')
            return render_template('auth_register.html')
        budget = request.form.get('budget')
        account_type = request.form.get('account_type', 'parent')
        parent_email = request.form.get('parent_email', '').strip().lower()
        age = request.form.get('age')
        
        # Validate password strength
        if len(password) < 8:
            flash('Password must be at least 8 characters long.', 'error')
            return render_template('auth_register.html')

        parent_id = None
        atype = (account_type or 'parent').strip().lower()
        resolved_type: AccountType | None = None
        if atype == 'parent':
            resolved_type = AccountType.PARENT
        elif atype == 'child':
            resolved_type = AccountType.CHILD
        elif atype == 'individual':
            resolved_type = AccountType.INDIVIDUAL
        else:
            flash('Invalid account type.', 'error')
            return render_template('auth_register.html')

        existing_same_email = (
            db_session.query(User)
            .filter(User.email == email)
            .order_by(User.id.asc())
            .all()
        )
        if existing_same_email:
            existing_types = {u.account_type for u in existing_same_email if getattr(u, 'account_type', None)}
            dual_allowed = {AccountType.PARENT, AccountType.INDIVIDUAL}
            # Allow exactly dual-profile pairing on same email: parent + individual.
            if resolved_type not in dual_allowed:
                flash('Email already registered.', 'error')
                return render_template('auth_register.html')
            if resolved_type in existing_types:
                flash('This account type already exists for that email.', 'error')
                return render_template('auth_register.html')
            if not existing_types.issubset(dual_allowed):
                flash('Email already registered with a non-switchable account type.', 'error')
                return render_template('auth_register.html')
            if len(existing_types) >= 2:
                flash('Both parent and personal profiles already exist for this email.', 'error')
                return render_template('auth_register.html')

        age_int = int(age) if age not in (None, '',) else None

        if resolved_type == AccountType.INDIVIDUAL:
            if age_int is None:
                flash('Age is required for individual accounts (18+).', 'error')
                return render_template('auth_register.html')
            if age_int < 18:
                flash('Individual accounts require age 18 or older.', 'error')
                return render_template('auth_register.html')

        if resolved_type == AccountType.CHILD and parent_email:
            parent = db_session.query(User).filter_by(email=parent_email).first()
            if not parent:
                flash('Parent account not found. Please check the email.', 'error')
                return render_template('auth_register.html')
            if parent.account_type != AccountType.PARENT:
                flash('The specified account is not a parent account.', 'error')
                return render_template('auth_register.html')
            parent_id = parent.id

        gender_norm = normalize_user_gender(request.form.get('gender'))
        if resolved_type == AccountType.PARENT:
            nickname = _parent_prefixed_welcome_nickname(nickname, full_name, gender_norm)

        user = User(
            email=email,
            password_hash=generate_password_hash(password),
            full_name=full_name,
            nickname=nickname,
            gender=gender_norm,
            budget_monthly=float(budget) if budget else None,
            account_type=resolved_type,
            role='parent' if resolved_type == AccountType.PARENT else 'user',
            parent_id=parent_id,
            age=age_int,
            theme_mode='light',
        )
        
        db_session.add(user)
        db_session.flush()  # Get user ID
        
        # Create default categories for new user.
        # Child accounts get minor-focused expense categories only.
        default_categories = _default_categories_for_account_type(resolved_type)
        
        for cat_data in default_categories:
            category = Category(
                name=cat_data['name'],
                type=cat_data['type'],
                user_id=user.id
            )
            db_session.add(category)
        
        db_session.commit()

        if resolved_type == AccountType.CHILD and parent_id:
            try:
                parent_u = db_session.query(User).filter_by(id=parent_id).first()
                ch_u = db_session.query(User).filter_by(id=user.id).first()
                if parent_u and ch_u:
                    _sync_parent_banking_links_into_child(parent_u, ch_u)
                    db_session.commit()
            except Exception:
                db_session.rollback()

        # Send a welcome email asynchronously (non-blocking)
        try:
            threading.Thread(target=send_email, args=(
                user.email,
                'Welcome to FinWise_AI',
                f'Hi {user_greeting_name(user)},\n\nWelcome to FinWise_AI! Your account has been created successfully.'
            ), daemon=True).start()
        except Exception:
            try:
                send_email(
                    user.email,
                    'Welcome to FinWise_AI',
                    f'Hi {user_greeting_name(user)},\n\nWelcome to FinWise_AI! Your account has been created successfully.'
                )
            except Exception:
                pass
        
        log_audit(user.id, 'user_registered', details=f'New user registered: {email}', request_obj=request)
        
        flash('Account created successfully! Default categories have been added. Please login.', 'success')
        return redirect(url_for('login', registered=1))
    
    return render_template('auth_register.html')

@app.route('/logout')
def logout():
    """User logout"""
    user_id = session.get('user_id')
    if user_id:
        log_audit(user_id, 'logout', request_obj=request)
    session.clear()
    flash('You have been logged out.', 'info')
    return redirect(url_for('login'))

@app.route('/dashboard')
@login_required
def dashboard():
    """Main dashboard"""
    user = get_current_user()
    if not user:
        return redirect(url_for('login'))

    if user.account_type == AccountType.CHILD:
        _prune_child_audit_logs_older_than_hours(24, child_user_id=user.id)

    # Personal accounts use /individual/dashboard; keep /dashboard for parent & child only.
    if user.account_type == AccountType.INDIVIDUAL and request.endpoint == 'dashboard':
        return redirect(url_for('individual_dashboard'))

    ist_now = datetime.now(_ist_tzinfo())
    today = ist_now.date()

    # Month for charts/KPIs: YYYY-MM from URL when provided, else current IST month (always full calendar month).
    # Transaction *table*: filtered by this range only when `month` is present in the query string (explicit filter).
    raw_month_arg = (request.args.get('month') or '').strip()
    month_filter_active = bool(raw_month_arg and len(raw_month_arg) >= 7)
    chart_month_str = raw_month_arg[:7] if month_filter_active else ist_now.strftime('%Y-%m')

    month_str = chart_month_str
    start_day = 1
    try:
        parts = month_str.split('-')
        year, month = int(parts[0]), int(parts[1])
        if month < 1 or month > 12:
            raise ValueError('bad month')
        start_day = 1
        start_date = date(year, month, start_day)
        if month == 12:
            end_date = date(year + 1, 1, 1)
        else:
            end_date = date(year, month + 1, 1)
        month_str = f'{year:04d}-{month:02d}'
    except Exception:
        y, m = today.year, today.month
        start_day = 1
        start_date = date(y, m, start_day)
        if m == 12:
            end_date = date(y + 1, 1, 1)
        else:
            end_date = date(y, m + 1, 1)
        month_str = f'{y:04d}-{m:02d}'
        chart_month_str = month_str
    
    # Get transactions (parent sees combined family ledger: self + all linked children)
    child_ids = []
    if user.account_type == AccountType.PARENT:
        child_ids = [c.id for c in (user.children or []) if c and hasattr(c, 'id')]
        user_ids = [user.id] + child_ids
        metrics_query = db_session.query(Transaction).filter(
            Transaction.user_id.in_(user_ids),
            Transaction.date >= start_date,
            Transaction.date < end_date,
        )
        if month_filter_active:
            table_base_query = metrics_query
        else:
            table_base_query = db_session.query(Transaction).filter(Transaction.user_id.in_(user_ids))
    else:
        user_ids = [user.id]
        metrics_query = db_session.query(Transaction).filter(
            Transaction.user_id == user.id,
            Transaction.date >= start_date,
            Transaction.date < end_date,
        )
        if month_filter_active:
            table_base_query = metrics_query
        else:
            table_base_query = db_session.query(Transaction).filter(Transaction.user_id == user.id)

    filter_category_id = request.args.get('category_id', type=int)
    filter_payment = (request.args.get('payment') or '').strip().lower()
    if filter_payment not in ('', 'upi', 'manual', 'upi_income', 'manual_income'):
        filter_payment = ''

    _txn_recency = (
        Transaction.date.desc(),
        nullslast(Transaction.transaction_time.desc()),
        Transaction.id.desc(),
    )

    try:
        transactions = metrics_query.order_by(*_txn_recency).all() or []
    except Exception:
        transactions = []

    try:
        table_limit = 500
        if month_filter_active:
            rows_table = table_base_query.order_by(*_txn_recency).all() or []
        else:
            rows_table = (
                table_base_query.order_by(*_txn_recency).limit(table_limit).all() or []
            )
    except Exception:
        rows_table = []

    transactions_display = rows_table
    if filter_category_id:
        transactions_display = [t for t in transactions_display if getattr(t, 'category_id', None) == filter_category_id]
    if filter_payment == 'upi':
        transactions_display = [
            t for t in transactions_display if getattr(t, 'payment_method', 'manual') == 'upi'
        ]
    elif filter_payment == 'manual':
        transactions_display = [
            t for t in transactions_display if getattr(t, 'payment_method', 'manual') != 'upi'
        ]
    elif filter_payment == 'upi_income':
        transactions_display = [
            t for t in transactions_display
            if getattr(t, 'payment_method', 'manual') == 'upi'
            and t.category
            and t.category.type == 'income'
            and transaction_counts_toward_income_totals(t)
        ]
    elif filter_payment == 'manual_income':
        transactions_display = [
            t for t in transactions_display
            if getattr(t, 'payment_method', 'manual') != 'upi'
            and t.category
            and t.category.type == 'income'
            and transaction_counts_toward_income_totals(t)
        ]
    
    try:
        categories = db_session.query(Category).filter_by(user_id=user.id).all() or []
        # If user has no categories, create account-aware defaults.
        if not categories:
            default_categories = _default_categories_for_account_type(user.account_type)
            for cat_data in default_categories:
                category = Category(
                    name=cat_data['name'],
                    type=cat_data['type'],
                    user_id=user.id
                )
                db_session.add(category)
            db_session.commit()
            categories = db_session.query(Category).filter_by(user_id=user.id).all() or []
        elif user.account_type == AccountType.CHILD:
            # Backfill minor-focused categories for existing child accounts.
            existing_names = {(c.name or '').strip().lower() for c in categories}
            missing_minor = [
                c for c in DEFAULT_CATEGORIES_CHILD_MINOR
                if (c['name'] or '').strip().lower() not in existing_names
            ]
            if missing_minor:
                for cat_data in missing_minor:
                    db_session.add(
                        Category(name=cat_data['name'], type='expense', user_id=user.id)
                    )
                db_session.commit()
                categories = db_session.query(Category).filter_by(user_id=user.id).all() or []
    except Exception as e:
        print(f"Error fetching/creating categories: {e}")
        categories = []

    add_transaction_categories = categories
    if user.account_type == AccountType.CHILD:
        add_transaction_categories = [
            c for c in categories if (getattr(c, 'type', '') or '').strip().lower() == 'expense'
        ]
    
    # Calculate totals (UPI pending/failed excluded via helpers)
    income_total = sum(t.amount for t in transactions if transaction_counts_toward_income_totals(t))
    expense_total = sum(t.amount for t in transactions if transaction_counts_toward_expense_totals(t))
    upi_expense_total = sum(
        t.amount for t in transactions
        if transaction_counts_toward_expense_totals(t) and getattr(t, 'payment_method', 'manual') == 'upi'
    )
    manual_expense_total = sum(
        t.amount for t in transactions
        if transaction_counts_toward_expense_totals(t) and getattr(t, 'payment_method', 'manual') != 'upi'
    )
    period_transaction_count = len(transactions or [])
    recent_upi = sorted(
        [t for t in transactions if getattr(t, 'payment_method', 'manual') == 'upi'],
        key=lambda x: (x.transaction_time or datetime.utcnow()),
        reverse=True,
    )[:8]

    # Smart dashboard: greeting slot + week comparison + heatmap + predictive
    greet_period = greet_period_ist()

    viewing_current_month = (start_date.year == today.year and start_date.month == today.month)
    week_compare_msg = None
    week_pct_change = None
    this_week_exp = 0.0
    last_week_exp = 0.0
    if viewing_current_month:
        w_end = today
        w_start = today - timedelta(days=6)
        l_end = w_start - timedelta(days=1)
        l_start = l_end - timedelta(days=6)

        def _exp_between(a, b):
            return sum(
                (t.amount or 0)
                for t in transactions
                if transaction_counts_toward_expense_totals(t)
                and t.date
                and a <= t.date <= b
            )

        this_week_exp = _exp_between(w_start, w_end)
        last_week_exp = _exp_between(l_start, l_end)
        if last_week_exp > 0:
            week_pct_change = round((this_week_exp - last_week_exp) / last_week_exp * 100)
            week_compare_msg = (
                f"You spent {abs(week_pct_change)}% {'more' if week_pct_change > 0 else 'less'} "
                f"this week than last week."
            )
        elif this_week_exp > 0 and last_week_exp == 0:
            week_compare_msg = "Activity picked up this week — no expenses were logged in the previous week."

    weekday_heatmap = [0.0] * 7
    for _t in transactions:
        if (
            not _t
            or not _t.category
            or _t.category.type != 'expense'
            or not transaction_counts_toward_expense_totals(_t)
            or not _t.date
        ):
            continue
        weekday_heatmap[_t.date.weekday()] += float(_t.amount or 0)

    prev_month_start = start_date - timedelta(days=1)
    prev_month_start = prev_month_start.replace(day=1)
    prev_month_end = start_date
    prev_month_exp = 0.0
    try:
        prev_q = db_session.query(Transaction).filter(
            Transaction.user_id.in_(user_ids),
            Transaction.date >= prev_month_start,
            Transaction.date < prev_month_end,
        )
        prev_rows = prev_q.all() or []
        prev_month_exp = sum(
            (t.amount or 0) for t in prev_rows if transaction_counts_toward_expense_totals(t)
        )
    except Exception:
        prev_month_exp = 0.0
    mom_pct = None
    if prev_month_exp > 0:
        mom_pct = round((expense_total - prev_month_exp) / prev_month_exp * 100)

    smart_insights = []
    budget_val = float(user.budget_monthly or 0)
    if budget_val > 0:
        use_pct = (expense_total / budget_val) * 100
        if use_pct >= 95:
            smart_insights.append(
                {
                    'icon': '⚠️',
                    'type': 'danger',
                    'text': 'You are at or over your monthly budget. Pause non-essential spending.',
                }
            )
        elif use_pct >= 80:
            smart_insights.append(
                {
                    'icon': '⚠️',
                    'type': 'warning',
                    'text': 'You are nearing your monthly budget limit.',
                }
            )
        elif use_pct >= 60:
            smart_insights.append(
                {
                    'icon': '💡',
                    'type': 'info',
                    'text': 'Budget is on track — keep monitoring the last week of the month.',
                }
            )

    # Get pending approval requests for parents
    pending_approvals = []
    child_pending_approvals_count = 0
    try:
        if user and user.account_type == AccountType.PARENT:
            pending_approvals = db_session.query(ApprovalRequest).filter_by(
                parent_id=user.id,
                status=ApprovalStatus.PENDING
            ).order_by(ApprovalRequest.requested_at.desc()).limit(10).all() or []
        elif user and user.account_type == AccountType.CHILD:
            child_pending_approvals_count = (
                db_session.query(ApprovalRequest)
                .filter_by(child_id=user.id, status=ApprovalStatus.PENDING)
                .count()
                or 0
            )
    except Exception as e:
        print(f"Error fetching pending approvals: {e}")
        pending_approvals = []
        child_pending_approvals_count = 0
    
    # Prepare chart data
    expense_by_category = {}
    timeseries_data = {}
    
    for t in transactions:
        if not t or not t.category or not hasattr(t.category, 'type') or not hasattr(t, 'status'):
            continue
            
        if t.category.type == 'expense' and transaction_counts_toward_expense_totals(t):
            cat_name = t.category.name or 'Unknown'
            expense_by_category[cat_name] = expense_by_category.get(cat_name, 0) + (t.amount or 0)
            
            if t.date:
                day_key = t.date.isoformat()
                if day_key not in timeseries_data:
                    timeseries_data[day_key] = {'income': 0, 'expense': 0}
                timeseries_data[day_key]['expense'] += (t.amount or 0)
        
        if t.category.type == 'income' and transaction_counts_toward_income_totals(t):
            if t.date:
                day_key = t.date.isoformat()
                if day_key not in timeseries_data:
                    timeseries_data[day_key] = {'income': 0, 'expense': 0}
                timeseries_data[day_key]['income'] += (t.amount or 0)

    if expense_by_category:
        top_name, top_amt = max(expense_by_category.items(), key=lambda x: x[1])
        if top_amt > 0:
            smart_insights.append(
                {
                    'icon': '💡',
                    'type': 'tip',
                    'text': (
                        f'Try trimming {top_name} — it is your top spend this month '
                        f'(₹{top_amt:,.0f}).'
                    ),
                }
            )

    child_dashboard_highlights = None
    if user.account_type == AccountType.CHILD:
        top_category_name = None
        top_category_amount = 0.0
        if expense_by_category:
            top_category_name, top_category_amount = max(
                expense_by_category.items(), key=lambda x: x[1]
            )
        small_spends_count = sum(
            1
            for t in transactions
            if t
            and transaction_counts_toward_expense_totals(t)
            and float(t.amount or 0) <= 200
        )
        large_spends_count = sum(
            1
            for t in transactions
            if t
            and transaction_counts_toward_expense_totals(t)
            and float(t.amount or 0) >= float(CHILD_SPENDING_LIMIT)
        )
        weekday_total = sum(weekday_heatmap) or 0.0
        weekend_spend = float(weekday_heatmap[5] + weekday_heatmap[6]) if len(weekday_heatmap) >= 7 else 0.0
        weekend_share_pct = int(round((weekend_spend / weekday_total) * 100)) if weekday_total > 0 else 0

        days_in_chart_month = calendar.monthrange(start_date.year, start_date.month)[1]
        if today.year == start_date.year and today.month == start_date.month:
            days_left = max(1, days_in_chart_month - today.day + 1)
        else:
            days_left = days_in_chart_month
        budget_left = max(0.0, float((user.budget_monthly or 0) - expense_total))
        daily_safe_spend = (budget_left / days_left) if (user.budget_monthly or 0) > 0 else 0.0
        spent_today = 0.0
        if today.year == start_date.year and today.month == start_date.month:
            spent_today = sum(
                float(t.amount or 0)
                for t in transactions
                if t
                and t.date == today
                and transaction_counts_toward_expense_totals(t)
            )
        today_remaining = max(0.0, daily_safe_spend - spent_today)
        today_overspend = max(0.0, spent_today - daily_safe_spend)
        today_usage_pct = 0
        if daily_safe_spend > 0:
            today_usage_pct = int(
                max(0, min(100, round((float(spent_today) / float(daily_safe_spend)) * 100)))
            )

        budget_used_pct = 0
        if (user.budget_monthly or 0) > 0:
            budget_used_pct = int(
                max(
                    0,
                    min(
                        100,
                        round((float(expense_total or 0) / float(user.budget_monthly or 1)) * 100),
                    ),
                )
            )
        target_pace_label = 'On track'
        if budget_used_pct >= 90:
            target_pace_label = 'Critical'
        elif budget_used_pct >= 75:
            target_pace_label = 'Watch'

        top_category_share_pct = 0
        if float(expense_total or 0) > 0:
            top_category_share_pct = int(
                round((float(top_category_amount or 0) / float(expense_total or 1)) * 100)
            )

        # Recent 7-day no-spend streak: consecutive days from today backwards with no expense.
        expense_dates = {
            t.date
            for t in transactions
            if t
            and t.date
            and transaction_counts_toward_expense_totals(t)
        }
        no_spend_streak_days = 0
        check_from = today
        for _ in range(7):
            if check_from in expense_dates:
                break
            no_spend_streak_days += 1
            check_from = check_from - timedelta(days=1)

        days_elapsed = days_in_chart_month
        if today.year == start_date.year and today.month == start_date.month:
            days_elapsed = max(1, today.day)
        projected_month_expense = (
            (float(expense_total or 0) / float(days_elapsed)) * float(days_in_chart_month)
            if days_elapsed > 0
            else float(expense_total or 0)
        )
        projected_vs_budget_pct = 0
        if (user.budget_monthly or 0) > 0:
            projected_vs_budget_pct = int(
                max(
                    0,
                    min(
                        200,
                        round((projected_month_expense / float(user.budget_monthly or 1)) * 100),
                    ),
                )
            )
        approval_risk_label = 'Low risk'
        if large_spends_count >= 2:
            approval_risk_label = 'High risk'
        elif large_spends_count == 1:
            approval_risk_label = 'Medium risk'

        child_dashboard_highlights = {
            'top_category_name': top_category_name,
            'top_category_amount': float(top_category_amount or 0),
            'top_category_share_pct': int(top_category_share_pct),
            'small_spends_count': int(small_spends_count),
            'large_spends_count': int(large_spends_count),
            'weekend_share_pct': weekend_share_pct,
            'daily_safe_spend': float(daily_safe_spend),
            'spent_today': float(spent_today),
            'today_remaining': float(today_remaining),
            'today_overspend': float(today_overspend),
            'today_usage_pct': int(today_usage_pct),
            'budget_left': float(budget_left),
            'days_left': int(days_left),
            'budget_used_pct': int(budget_used_pct),
            'target_pace_label': target_pace_label,
            'no_spend_streak_days': int(no_spend_streak_days),
            'projected_month_expense': float(projected_month_expense),
            'projected_vs_budget_pct': int(projected_vs_budget_pct),
            'approval_risk_label': approval_risk_label,
        }
    
    # Sort timeseries by date
    sorted_dates = sorted(timeseries_data.keys())
    
    charts_data = {
        'totals': {
            'income': income_total,
            'expense': expense_total
        },
        'budget': user.budget_monthly,
        'expenseByCategory': {
            'labels': list(expense_by_category.keys()),
            'data': list(expense_by_category.values())
        },
        'timeseries': {
            'labels': sorted_dates,
            'income': [timeseries_data[d]['income'] for d in sorted_dates],
            'expense': [timeseries_data[d]['expense'] for d in sorted_dates]
        },
        'upiVsManual': {
            'labels': ['UPI', 'Manual'],
            'data': [upi_expense_total, manual_expense_total],
        },
        'upiSpendTotal': upi_expense_total,
        'transactionCount': period_transaction_count,
        'weekdayHeatmap': {
            'labels': ['Mon', 'Tue', 'Wed', 'Thu', 'Fri', 'Sat', 'Sun'],
            'data': weekday_heatmap,
        },
        'weeklyCompare': {
            'this_week': this_week_exp,
            'last_week': last_week_exp,
            'pct_change': week_pct_change,
            'message': week_compare_msg,
        },
        'monthOverMonth': {
            'previous_expense': prev_month_exp,
            'current_expense': expense_total,
            'pct_change': mom_pct,
        },
    }

    dashboard_bank_accounts = _user_active_bank_accounts(user)
    dashboard_upi_recent = []
    try:
        dashboard_upi_recent = (
            db_session.query(Transaction)
            .filter(
                Transaction.user_id == user.id,
                Transaction.payment_method == 'upi',
            )
            .order_by(Transaction.transaction_time.desc())
            .limit(8)
            .all()
            or []
        )
    except Exception:
        dashboard_upi_recent = []

    spft_dashboard_route = getattr(g, 'spft_dashboard_route', None) or 'dashboard'
    individual_account_mode = bool(getattr(g, 'individual_account_mode', False))
    g.pop('spft_dashboard_route', None)
    g.pop('individual_account_mode', None)

    goal_subject_id = user.id
    saving_goal_widget = None
    try:
        ag = get_active_goal(db_session, goal_subject_id)
        if ag:
            refresh_saving_goal(db_session, ag)
            today_sg = datetime.now(_ist_tzinfo()).date()
            saved_sg = float(ag.saved_amount or 0)
            target_sg = float(ag.target_amount or 0)
            saving_goal_widget = {
                'subject_label': None,
                'goal_id': ag.id,
                'target': target_sg,
                'saved': saved_sg,
                'pct': progress_pct(saved_sg, target_sg),
                'pace': pace_state_simple(
                    saved_sg, target_sg, today_sg, ag.start_date, ag.end_date
                ),
                'status': ag.status,
                'start': ag.start_date,
                'end': ag.end_date,
                'reminder': reminder_payload(ag, today_sg),
                'suggestion': suggestion_daily(
                    saved_sg, target_sg, today_sg, ag.end_date
                ),
                'completed': ag.status == 'completed' or saved_sg >= target_sg,
            }
        db_session.commit()
    except Exception:
        db_session.rollback()

    return render_template(
        'dashboard.html',
        user=user,
        transactions=transactions_display,
        categories=categories,
        add_transaction_categories=add_transaction_categories,
        is_child_account=(user.account_type == AccountType.CHILD),
        child_spending_limit_inr=int(CHILD_SPENDING_LIMIT),
        child_pending_approvals_count=child_pending_approvals_count,
        child_dashboard_highlights=child_dashboard_highlights,
        month=month_str,
        month_filter_active=month_filter_active,
        charts=charts_data,
        pending_approvals=pending_approvals,
        recent_upi_transactions=recent_upi,
        upi_expense_total=upi_expense_total,
        manual_expense_total=manual_expense_total,
        filter_category_id=filter_category_id,
        filter_payment=filter_payment,
        smart_insights=smart_insights,
        greet_period=greet_period,
        lovely_greet_message=resolve_lovely_greet_message(
            greet_period, getattr(user, 'gender', None)
        ),
        greet_emojis=GREET_EMOJIS_IST.get(greet_period, GREET_EMOJIS_IST['Morning']),
        lovely_greet_catalog=LOVELY_GREET_BY_PERIOD,
        greet_emoji_catalog=GREET_EMOJIS_IST,
        week_compare_msg=week_compare_msg,
        dashboard_start_day=start_day,
        dashboard_bank_accounts=dashboard_bank_accounts,
        dashboard_upi_recent=dashboard_upi_recent,
        spft_dashboard_route=spft_dashboard_route,
        individual_account_mode=individual_account_mode,
        saving_goal_widget=saving_goal_widget,
    )


@app.route('/individual/dashboard')
@login_required
def individual_dashboard():
    """Personal-finance home for users with account_type individual (18+)."""
    user = get_current_user()
    if not user:
        return redirect(url_for('login'))
    if user.account_type != AccountType.INDIVIDUAL:
        flash('That area is for individual (18+) accounts. Family accounts use the standard dashboard.', 'info')
        return redirect(url_for('dashboard'))
    g.spft_dashboard_route = 'individual_dashboard'
    g.individual_account_mode = True
    return dashboard()


@app.route('/individual/transactions')
@login_required
def individual_transactions_hub():
    user = get_current_user()
    if not user or user.account_type != AccountType.INDIVIDUAL:
        return redirect(url_for('dashboard'))
    return redirect(url_for('individual_dashboard', section='transactions') + '#recent-transactions')


@app.route('/individual/budget')
@login_required
def individual_budget_hub():
    user = get_current_user()
    if not user or user.account_type != AccountType.INDIVIDUAL:
        return redirect(url_for('dashboard'))
    return redirect(url_for('individual_dashboard') + '#stat-budget')


@app.route('/individual/reports')
@login_required
def individual_reports_hub():
    user = get_current_user()
    if not user or user.account_type != AccountType.INDIVIDUAL:
        return redirect(url_for('dashboard'))
    return redirect(url_for('individual_dashboard') + '#individual-reports-anchor')


@app.route('/budget/update', methods=['POST'])
@login_required
def update_monthly_budget():
    """Update the logged-in user's monthly budget from dashboard quick form."""
    user = get_current_user()
    if not user:
        return redirect(url_for('login'))
    raw = (request.form.get('budget_monthly') or '').strip()
    try:
        if raw == '':
            user.budget_monthly = None
            db_session.add(user)
            db_session.commit()
            log_audit(user.id, 'budget_updated', 'user', user.id, details='Monthly budget cleared', request_obj=request)
            flash('Monthly budget cleared.', 'success')
            return redirect_to_user_home(user)
        new_budget = float(raw)
        if new_budget < 0:
            raise ValueError('negative')
        user.budget_monthly = new_budget
        db_session.add(user)
        db_session.commit()
        log_audit(
            user.id,
            'budget_updated',
            'user',
            user.id,
            details=f'Monthly budget set to ₹{new_budget:.2f}',
            request_obj=request,
        )
        flash('Monthly budget updated successfully.', 'success')
    except Exception:
        db_session.rollback()
        flash('Enter a valid monthly budget amount.', 'error')
    return redirect_to_user_home(user)


@app.route('/goals')
@login_required
def saving_goals_page():
    """Set and review monthly saving targets (progress = income − expenses in range)."""
    user = get_current_user()
    if not user:
        return redirect(url_for('login'))
    _sync_saving_goals_for_user(user.id)
    active = get_active_goal(db_session, user.id)
    try:
        history = (
            db_session.query(SavingGoal)
            .filter_by(user_id=user.id)
            .order_by(SavingGoal.id.desc())
            .limit(12)
            .all()
            or []
        )
    except Exception:
        history = []
    history_for_table = [g for g in history if not active or g.id != active.id]
    ist = datetime.now(_ist_tzinfo())
    y, m = ist.year, ist.month
    last = calendar.monthrange(y, m)[1]
    default_start = date(y, m, 1)
    default_end = date(y, m, last)
    today = ist.date()
    widget = None
    if active:
        refresh_saving_goal(db_session, active)
        try:
            db_session.commit()
        except Exception:
            db_session.rollback()
        saved = float(active.saved_amount or 0)
        target = float(active.target_amount or 0)
        widget = {
            'goal_id': active.id,
            'target': target,
            'saved': saved,
            'pct': progress_pct(saved, target),
            'pace': pace_state_simple(
                saved, target, today, active.start_date, active.end_date
            ),
            'status': active.status,
            'start': active.start_date,
            'end': active.end_date,
            'reminder': reminder_payload(active, today),
            'suggestion': suggestion_daily(saved, target, today, active.end_date),
            'completed': active.status == 'completed' or saved >= target,
        }
    return render_template(
        'saving_goals.html',
        user=user,
        active_goal=active,
        goal_history=history,
        goal_history_table=history_for_table,
        default_start=default_start,
        default_end=default_end,
        saving_goal_widget=widget,
    )


@app.route('/set_goal', methods=['POST'])
@login_required
def set_goal():
    user = get_current_user()
    if not user:
        return redirect(url_for('login'))
    try:
        target = float(request.form.get('target_amount', 0) or 0)
        if target <= 0:
            flash('Enter a target amount greater than zero.', 'error')
            return redirect(url_for('saving_goals_page'))
        start = datetime.strptime(
            (request.form.get('start_date') or '').strip(), '%Y-%m-%d'
        ).date()
        end = datetime.strptime(
            (request.form.get('end_date') or '').strip(), '%Y-%m-%d'
        ).date()
        if end < start:
            flash('End date must be on or after start date.', 'error')
            return redirect(url_for('saving_goals_page'))
        for g in (
            db_session.query(SavingGoal)
            .filter_by(user_id=user.id, status='active')
            .all()
        ):
            g.status = 'cancelled'
            db_session.add(g)
        ng = SavingGoal(
            user_id=user.id,
            target_amount=target,
            saved_amount=0.0,
            start_date=start,
            end_date=end,
            status='active',
        )
        db_session.add(ng)
        db_session.flush()
        refresh_saving_goal(db_session, ng)
        db_session.commit()
        flash('Monthly saving goal saved. Progress updates as you add transactions.', 'success')
    except Exception as e:
        db_session.rollback()
        flash(f'Could not save goal: {e}', 'error')
    return redirect(url_for('saving_goals_page'))


@app.route('/update_goal/<int:goal_id>', methods=['POST'])
@login_required
def update_goal(goal_id):
    user = get_current_user()
    if not user:
        return redirect(url_for('login'))
    g = (
        db_session.query(SavingGoal)
        .filter_by(id=goal_id, user_id=user.id)
        .first()
    )
    if not g or g.status != 'active':
        flash('No active goal to update.', 'error')
        return redirect(url_for('saving_goals_page'))
    try:
        target = float(request.form.get('target_amount', g.target_amount) or 0)
        if target <= 0:
            flash('Target must be greater than zero.', 'error')
            return redirect(url_for('saving_goals_page'))
        start = datetime.strptime(
            (request.form.get('start_date') or g.start_date.isoformat()).strip(),
            '%Y-%m-%d',
        ).date()
        end = datetime.strptime(
            (request.form.get('end_date') or g.end_date.isoformat()).strip(),
            '%Y-%m-%d',
        ).date()
        if end < start:
            flash('End date must be on or after start date.', 'error')
            return redirect(url_for('saving_goals_page'))
        g.target_amount = target
        g.start_date = start
        g.end_date = end
        db_session.add(g)
        refresh_saving_goal(db_session, g)
        db_session.commit()
        flash('Saving goal updated.', 'success')
    except Exception as e:
        db_session.rollback()
        flash(f'Could not update goal: {e}', 'error')
    return redirect(url_for('saving_goals_page'))


@app.route('/delete_goal/<int:goal_id>', methods=['POST'])
@login_required
def delete_goal(goal_id):
    """Remove a saving goal row owned by the current user."""
    user = get_current_user()
    if not user:
        return redirect(url_for('login'))
    g = (
        db_session.query(SavingGoal)
        .filter_by(id=goal_id, user_id=user.id)
        .first()
    )
    if not g:
        flash('Goal not found.', 'error')
        return redirect(url_for('saving_goals_page'))
    try:
        db_session.delete(g)
        db_session.commit()
        flash('Goal deleted.', 'success')
    except Exception as e:
        db_session.rollback()
        flash(f'Could not delete goal: {e}', 'error')
    return redirect(url_for('saving_goals_page'))


@app.route('/check_goal_status')
@login_required
def check_goal_status():
    """JSON for dashboards and reminder popups."""
    user = get_current_user()
    if not user:
        return jsonify(ok=False, error='unauthorized'), 401
    today = datetime.now(_ist_tzinfo()).date()
    goal = get_active_goal(db_session, user.id)
    if not goal:
        return jsonify(
            ok=True,
            has_goal=False,
            goal_id=None,
            active=False,
            reminder=None,
            completed=False,
            celebration=False,
        )
    payload = serialize_goal_for_api(db_session, goal, today)
    try:
        db_session.commit()
    except Exception:
        db_session.rollback()
    return jsonify(payload)


@app.route('/transactions/create', methods=['POST'])
@login_required
def create_transaction():
    """Create a new transaction"""
    user = get_current_user()
    
    try:
        amount = float(request.form.get('amount', 0))
        category_id_str = request.form.get('category_id', '').strip()
        if not category_id_str:
            flash('Please select a category.', 'error')
            return redirect_to_user_home(user)
        category_id = int(category_id_str)
        transaction_date = datetime.strptime(request.form.get('date'), '%Y-%m-%d').date()
        description = request.form.get('description', '').strip()
        transaction_type = request.form.get('type', 'expense')
        
        location_lat, location_lng, location_address = parse_location_from_form(request.form)
        merchant_name = request.form.get('merchant_name', '').strip()
        if user.account_type == AccountType.CHILD and (location_lat is None or location_lng is None):
            flash(
                'Child account transactions require location capture. Please allow location access and try again.',
                'error',
            )
            return redirect_to_user_home(user)
        
        category = db_session.query(Category).filter_by(id=category_id, user_id=user.id).first()
        if not category:
            flash('Invalid category.', 'error')
            return redirect_to_user_home(user)
        if user.account_type == AccountType.CHILD and (category.type or '').strip().lower() != 'expense':
            flash('Child account transactions can use expense categories only.', 'error')
            return redirect_to_user_home(user)
        if user.account_type == AccountType.CHILD:
            transaction_type = 'expense'
        
        # Check spending limit for children
        can_proceed, error_msg = check_spending_limit(user, amount)
        
        if not can_proceed:
            # Create approval request
            if user.parent_id:
                approval_request = ApprovalRequest(
                    child_id=user.id,
                    parent_id=user.parent_id,
                    amount=amount,
                    description=description or f"Transaction requiring approval: ₹{amount}"
                )
                db_session.add(approval_request)
                db_session.flush()  # Get the ID
                
                # Create pending transaction
                transaction = Transaction(
                    date=transaction_date,
                    amount=amount,
                    description=description,
                    category_id=category_id,
                    user_id=user.id,
                    status=TransactionStatus.PENDING_APPROVAL,
                    payment_method='manual',
                    location_lat=location_lat,
                    location_lng=location_lng,
                    location_address=location_address,
                    merchant_name=merchant_name
                )
                transaction.approval_request = approval_request
                approval_request.transaction = transaction
                db_session.add(transaction)
                db_session.commit()

                notify_parent_for_child_transaction(user, transaction, stage='pending_approval')
                create_user_notification(
                    user.id,
                    'Request sent',
                    f"₹{amount:.2f} expense is waiting for your parent’s approval.",
                    'approval',
                )

                # Send WebSocket notification to parent
                try:
                    socketio.emit('new_approval_request', {
                        'parent_id': user.parent_id,
                        'child_name': user.full_name or user.email,
                        'amount': amount,
                        'request_id': approval_request.id
                    }, room=f'user_{user.parent_id}')
                except:
                    pass  # WebSocket not critical
                
                log_audit(user.id, 'approval_requested', 'transaction', transaction.id, 
                         f'Amount: ₹{amount}', request)
                
                flash('Transaction requires parent approval. Waiting for approval...', 'warning')
            else:
                flash(error_msg, 'error')
            return redirect_to_user_home(user)
        
        # Create transaction
        transaction = Transaction(
            date=transaction_date,
            amount=amount,
            description=description,
            category_id=category_id,
            user_id=user.id,
            status=TransactionStatus.COMPLETED,
            payment_method='manual',
            location_lat=location_lat,
            location_lng=location_lng,
            location_address=location_address,
            merchant_name=merchant_name
        )
        
        db_session.add(transaction)
        db_session.commit()
        _sync_saving_goals_for_user(user.id)
        if transaction_counts_toward_expense_totals(transaction):
            maybe_notify_budget_threshold(user.id, transaction.date)
        notify_parent_for_child_transaction(user, transaction, stage='recorded')

        log_audit(user.id, 'transaction_created', 'transaction', transaction.id, 
                 f'Amount: ₹{amount}, Type: {transaction_type}', request)
        
        flash('Transaction added successfully!', 'success')
    except Exception as e:
        db_session.rollback()
        flash(f'Error creating transaction: {str(e)}', 'error')
    
    return redirect_to_user_home(user)

@app.route('/categories/create', methods=['POST'])
@login_required
def create_category():
    """Create a new category"""
    user = get_current_user()
    
    try:
        name = request.form.get('name', '').strip()
        category_type = request.form.get('type', 'expense')
        if user.account_type == AccountType.CHILD:
            category_type = 'expense'
        
        if not name:
            flash('Category name is required.', 'error')
            return redirect_to_user_home(user)
        
        # Check if category already exists
        existing = db_session.query(Category).filter_by(
            user_id=user.id,
            name=name
        ).first()
        
        if existing:
            flash('Category already exists.', 'error')
            return redirect_to_user_home(user)
        
        category = Category(
            name=name,
            type=category_type,
            user_id=user.id
        )
        
        db_session.add(category)
        db_session.commit()
        
        log_audit(user.id, 'category_created', 'category', category.id, f'Name: {name}, Type: {category_type}', request)
        
        flash('Category created successfully!', 'success')
    except Exception as e:
        db_session.rollback()
        flash(f'Error creating category: {str(e)}', 'error')
    
    return redirect_to_user_home(user)

@app.route('/transactions/<int:transaction_id>/delete', methods=['POST'])
@login_required
def delete_transaction(transaction_id):
    """Delete a transaction"""
    user = get_current_user()
    transaction = db_session.query(Transaction).filter_by(id=transaction_id).first()
    
    if not transaction:
        flash('Transaction not found.', 'error')
        return redirect_to_user_home(user)
    
    # Check permissions (parent: self + children; child/individual: own only)
    if user.account_type == AccountType.PARENT:
        child_ids = [c.id for c in (user.children or []) if c and hasattr(c, 'id')]
        if transaction.user_id not in [user.id] + child_ids:
            flash('You do not have permission to delete this transaction.', 'error')
            return redirect_to_user_home(user)
    elif transaction.user_id != user.id:
        flash('You do not have permission to delete this transaction.', 'error')
        return redirect_to_user_home(user)
    
    uid_del = transaction.user_id
    db_session.delete(transaction)
    db_session.commit()
    _sync_saving_goals_for_user(uid_del)

    log_audit(user.id, 'transaction_deleted', 'transaction', transaction_id, request_obj=request)
    flash('Transaction deleted successfully.', 'success')
    
    return redirect_to_user_home(user)

@app.route('/approvals')
@login_required
def approvals():
    """View approval requests"""
    user = get_current_user()
    
    requests_list = []
    try:
        if user.account_type == AccountType.PARENT:
            # Show requests from children
            requests_list = db_session.query(ApprovalRequest).filter_by(
                parent_id=user.id
            ).order_by(ApprovalRequest.requested_at.desc()).all() or []
        else:
            # Show own requests
            requests_list = db_session.query(ApprovalRequest).filter_by(
                child_id=user.id
            ).order_by(ApprovalRequest.requested_at.desc()).all() or []
    except Exception as e:
        print(f"Error fetching approval requests: {e}")
        requests_list = []
    
    return render_template('approvals.html', user=user, requests=requests_list)


@app.route('/view_requests')
@login_required
def view_requests():
    """Alias for approvals list (parent/child)."""
    return redirect(url_for('approvals'))


@app.route('/request_approval', methods=['GET'])
@login_required
def request_approval_info():
    """Spec route: high-value spends are created via Pay / Add expense (not POST here)."""
    return jsonify(
        ok=True,
        threshold_inr=int(CHILD_SPENDING_LIMIT),
        message=(
            'Child accounts: UPI or manual spends of ₹%s or more create a parent approval request.'
            % int(CHILD_SPENDING_LIMIT)
        ),
    )


@app.route('/upi/pending-approval/<int:request_id>')
@login_required
def child_upi_approval_pending(request_id: int):
    """Child-facing confirmation after a ≥ threshold UPI payment is queued for parent approval."""
    user = get_current_user()
    if not user:
        return redirect(url_for('login'))
    if user.account_type != AccountType.CHILD:
        flash('That screen is for child accounts.', 'info')
        return redirect(url_for('dashboard'))
    appr = (
        db_session.query(ApprovalRequest)
        .filter_by(id=request_id, child_id=user.id)
        .first()
    )
    if not appr:
        flash('Approval request not found.', 'error')
        return redirect(url_for('upi_payment_page'))
    txn = appr.transaction
    return render_template(
        'child_upi_approval_pending.html',
        user=user,
        approval=appr,
        pending_txn=txn,
        threshold=CHILD_SPENDING_LIMIT,
    )


@app.route('/approvals/<int:request_id>/approve', methods=['POST'])
@app.route('/approve_request/<int:request_id>', methods=['POST'])
@login_required
@parent_required
def approve_request(request_id):
    """Approve a transaction request"""
    user = get_current_user()
    approval_request = db_session.query(ApprovalRequest).filter_by(
        id=request_id,
        parent_id=user.id
    ).first()
    
    if not approval_request:
        flash('Approval request not found.', 'error')
        return redirect(url_for('approvals'))
    
    if approval_request.status != ApprovalStatus.PENDING:
        flash('This request has already been processed.', 'warning')
        return redirect(url_for('approvals'))

    if approval_request.transaction and approval_request.transaction.payment_method == 'upi':
        meta = {}
        if approval_request.metadata_json:
            try:
                meta = json.loads(approval_request.metadata_json)
            except Exception:
                meta = {}
        bid = meta.get('bank_account_id')
        pu = meta.get('payee_upi')
        if bid and pu:
            if not _apply_upi_bank_ledger(approval_request.transaction, int(bid), pu):
                flash(
                    'Linked bank has insufficient balance — payment cannot be completed.',
                    'error',
                )
                return redirect(url_for('approvals'))

    # Approve the request
    approval_request.status = ApprovalStatus.APPROVED
    approval_request.responded_at = datetime.utcnow()
    approval_request.parent_notes = request.form.get('notes', '').strip()
    
    # Update transaction status
    if approval_request.transaction:
        approval_request.transaction.status = TransactionStatus.COMPLETED
        if approval_request.transaction.payment_method == 'upi':
            approval_request.transaction.upi_payment_status = 'success'
        db_session.add(approval_request.transaction)
    
    db_session.add(approval_request)
    db_session.commit()
    _sync_saving_goals_for_user(approval_request.child_id)
    if approval_request.transaction:
        maybe_notify_budget_threshold(approval_request.child_id, approval_request.transaction.date)

    # Send WebSocket notification to child
    socketio.emit('approval_update', {
        'request_id': request_id,
        'status': 'approved',
        'message': 'Your transaction has been approved!'
    }, room=f'user_{approval_request.child_id}')
    try:
        if approval_request.transaction and approval_request.transaction.payment_method == 'upi':
            create_user_notification(
                approval_request.child_id,
                'UPI payment approved',
                f"Parent approved your UPI payment of ₹{approval_request.amount:.2f}.",
                'approval',
            )
        else:
            create_user_notification(
                approval_request.child_id,
                'Transaction approved',
                f"Your request for ₹{approval_request.amount:.2f} was approved.",
                'approval',
            )
    except Exception:
        pass
    
    log_audit(user.id, 'approval_granted', 'approval_request', request_id, 
             f'Amount: ₹{approval_request.amount}', request)
    
    flash('Transaction approved successfully!', 'success')
    return redirect(url_for('approvals'))

@app.route('/approvals/<int:request_id>/deny', methods=['POST'])
@app.route('/reject_request/<int:request_id>', methods=['POST'])
@login_required
@parent_required
def deny_request(request_id):
    """Deny a transaction request"""
    user = get_current_user()
    approval_request = db_session.query(ApprovalRequest).filter_by(
        id=request_id,
        parent_id=user.id
    ).first()
    
    if not approval_request:
        flash('Approval request not found.', 'error')
        return redirect(url_for('approvals'))
    
    if approval_request.status != ApprovalStatus.PENDING:
        flash('This request has already been processed.', 'warning')
        return redirect(url_for('approvals'))
    
    # Deny the request
    approval_request.status = ApprovalStatus.DENIED
    approval_request.responded_at = datetime.utcnow()
    approval_request.parent_notes = request.form.get('notes', '').strip()
    
    # Update transaction status
    if approval_request.transaction:
        approval_request.transaction.status = TransactionStatus.REJECTED
        if approval_request.transaction.payment_method == 'upi':
            approval_request.transaction.upi_payment_status = 'failed'
        db_session.add(approval_request.transaction)
    
    db_session.add(approval_request)
    db_session.commit()
    
    # Send WebSocket notification to child
    socketio.emit('approval_update', {
        'request_id': request_id,
        'status': 'denied',
        'message': 'Your transaction request has been denied.'
    }, room=f'user_{approval_request.child_id}')
    try:
        create_user_notification(
            approval_request.child_id,
            'Request denied',
            f"Your request for ₹{approval_request.amount:.2f} was denied.",
            'approval',
        )
    except Exception:
        pass
    
    log_audit(user.id, 'approval_denied', 'approval_request', request_id, 
             f'Amount: ₹{approval_request.amount}', request)
    
    flash('Transaction request denied.', 'info')
    return redirect(url_for('approvals'))

@app.route('/bank-accounts')
@login_required
def bank_accounts():
    """View bank accounts"""
    user = get_current_user()
    accounts = _user_active_bank_accounts(user)
    primary_label = None
    for a in accounts:
        if getattr(a, 'is_primary', False):
            primary_label = f'{a.bank_name} · {a.account_number_masked}'
            break
    return render_template(
        'bank_accounts.html',
        user=user,
        accounts=accounts,
        bank_primary_label=primary_label,
        parent_banking_read_only=_child_banking_read_only(user),
    )

@app.route('/bank-accounts/add', methods=['GET', 'POST'])
@app.route('/add_bank', methods=['GET', 'POST'])
@login_required
def add_bank_account():
    """Add a new bank account (multi-bank; generates FinWise_AI UPA username@spft)."""
    user = get_current_user()
    if _child_banking_read_only(user):
        flash(
            'Child accounts use your parent’s linked bank accounts. Ask them to add or change banks from their account.',
            'info',
        )
        return redirect(url_for('bank_accounts'))
    existing_bank_count = len(_user_active_bank_accounts(user))

    if request.method == 'POST':
        bank_key = request.form.get('bank_name', '').strip()
        account_number = request.form.get('account_number', '').strip()
        ifsc = request.form.get('ifsc_code', '').strip()
        holder = request.form.get('account_holder_name', '').strip()
        linked_mobile_raw = (request.form.get('linked_mobile') or '').strip()
        account_type = request.form.get('account_type', 'savings').strip()
        currency = request.form.get('currency', 'INR').strip()
        opening = request.form.get('opening_balance', '').strip()
        is_primary = request.form.get('is_primary') == '1'
        link_another = request.form.get('link_another') == '1'
        # First linked account is always primary so UPI / defaults behave predictably
        if existing_bank_count == 0:
            is_primary = True

        labels = {code: label for label, code in INDIAN_BANKS_CHOICES}
        bank_name = labels.get(bank_key, bank_key or '').strip() or 'Linked Bank'

        if not bank_key or not account_number or not ifsc or not holder or not linked_mobile_raw:
            flash(
                'Bank, account number, IFSC, account holder name, and linked mobile number (10-digit Indian) are required.',
                'error',
            )
            return render_template(
                'add_bank_account.html',
                user=user,
                indian_bank_sections=indian_bank_form_sections(),
                existing_bank_count=existing_bank_count,
            )

        if_ok, if_err = validate_ifsc(ifsc)
        if not if_ok:
            flash(if_err, 'error')
            return render_template(
                'add_bank_account.html',
                user=user,
                indian_bank_sections=indian_bank_form_sections(),
                existing_bank_count=existing_bank_count,
            )

        ok_m, e164_m, err_m = validate_indian_mobile(linked_mobile_raw)
        if not ok_m:
            flash(err_m or 'Enter a valid 10-digit Indian mobile registered on UPI for this bank.', 'error')
            return render_template(
                'add_bank_account.html',
                user=user,
                indian_bank_sections=indian_bank_form_sections(),
                existing_bank_count=existing_bank_count,
            )
        linked_mobile_encrypted = encrypt_data(e164_m)
        linked_mobile_masked = mask_mobile(e164_m)

        bal = 25000.0
        if opening:
            try:
                bal = float(opening)
            except ValueError:
                bal = 25000.0

        encrypted_account = encrypt_data(account_number)
        masked_account = mask_account_number(account_number)
        spft_vpa = allocate_spft_vpa(db_session, user.id, user.full_name, user.email)

        if is_primary:
            for acc in _user_active_bank_accounts(user):
                acc.is_primary = False
                db_session.add(acc)

        bank_account = BankAccount(
            user_id=user.id,
            bank_name=bank_name,
            account_number_encrypted=encrypted_account,
            account_number_masked=masked_account,
            account_type=account_type,
            currency=currency,
            balance=bal,
            ifsc_code=ifsc.strip().upper().replace(' ', ''),
            account_holder_name=holder,
            spft_upi_vpa=spft_vpa,
            is_primary=is_primary,
            link_verified=True,
            linked_mobile_encrypted=linked_mobile_encrypted,
            linked_mobile_masked=linked_mobile_masked,
        )

        db_session.add(bank_account)
        db_session.commit()

        create_user_notification(
            user.id,
            'Bank linked',
            f'{bank_name}: FinWise_AI UPI {spft_vpa} · Balance ₹{bal:,.2f} (simulated).',
            'upi',
        )
        log_audit(
            user.id,
            'bank_account_added',
            'bank_account',
            bank_account.id,
            f'Bank: {bank_name}',
            request,
        )

        if link_another:
            flash(
                f'Bank linked ({bank_name}). FinWise_AI UPI for this account: {spft_vpa}. '
                'You can add another account below (same or different bank). '
                'Set your UPI PIN anytime under Pay via UPI → UPI PIN.',
                'success',
            )
            return redirect(url_for('add_bank_account'))

        flash(
            f'Bank linked. Your FinWise_AI UPI for this account is {spft_vpa}. '
            'Set your UPI PIN under Pay via UPI → UPI PIN. '
            'You can link more accounts anytime from Bank Accounts.',
            'success',
        )
        return redirect(url_for('bank_accounts'))

    return render_template(
        'add_bank_account.html',
        user=user,
        indian_bank_sections=indian_bank_form_sections(),
        existing_bank_count=existing_bank_count,
    )

@app.route('/bank-accounts/<int:account_id>/sync', methods=['POST'])
@login_required
def sync_bank_account(account_id):
    """Sync bank account balance (simulated)"""
    user = get_current_user()
    if _child_banking_read_only(user):
        flash('Only your parent can sync linked bank accounts.', 'info')
        return redirect(url_for('bank_accounts'))
    account = db_session.query(BankAccount).filter_by(id=account_id, user_id=user.id).first()
    
    if not account:
        flash('Bank account not found.', 'error')
        return redirect(url_for('bank_accounts'))
    
    # Simulate balance sync (in production, this would call actual bank API)
    # For demo, we'll just update the last_synced timestamp
    account.last_synced = datetime.utcnow()
    db_session.commit()
    
    log_audit(user.id, 'bank_account_synced', 'bank_account', account_id, request_obj=request)
    flash('Bank account synced successfully!', 'success')
    
    return redirect(url_for('bank_accounts'))


@app.route('/bank-accounts/<int:account_id>/set-primary', methods=['POST'])
@login_required
def set_bank_account_primary(account_id):
    """Mark one linked account as primary for UPI defaults (only one primary per user)."""
    user = get_current_user()
    if _child_banking_read_only(user):
        flash('Only your parent can change which bank is primary.', 'info')
        return redirect(url_for('bank_accounts'))
    account = db_session.query(BankAccount).filter_by(
        id=account_id, user_id=user.id, is_active=True
    ).first()
    if not account:
        flash('Bank account not found.', 'error')
        return redirect(url_for('bank_accounts'))

    for acc in _user_active_bank_accounts(user):
        acc.is_primary = acc.id == account_id
        db_session.add(acc)
    db_session.commit()

    log_audit(
        user.id,
        'bank_account_primary_set',
        'bank_account',
        account_id,
        f'Primary: {account.bank_name}',
        request,
    )
    flash(f'Primary account set to {account.bank_name} ({account.account_number_masked}).', 'success')
    return redirect(url_for('bank_accounts'))


@app.route('/bank-accounts/<int:account_id>/remove', methods=['POST'])
@login_required
def remove_bank_account(account_id):
    """Soft-remove a linked bank (is_active=False). Preserves past transaction references."""
    user = get_current_user()
    if _child_banking_read_only(user):
        flash('Only your parent can remove linked bank accounts.', 'info')
        return redirect(url_for('bank_accounts'))
    account = db_session.query(BankAccount).filter_by(
        id=account_id, user_id=user.id, is_active=True
    ).first()
    if not account:
        flash('That account is not linked or was already removed.', 'warning')
        return redirect(url_for('bank_accounts'))

    was_primary = bool(account.is_primary)
    label = f'{account.bank_name} ({account.account_number_masked})'
    account.is_active = False
    account.is_primary = False
    db_session.add(account)

    if was_primary:
        remaining = (
            db_session.query(BankAccount)
            .filter(BankAccount.user_id == user.id, BankAccount.is_active.is_(True))
            .order_by(BankAccount.id.asc())
            .all()
        )
        if remaining:
            for r in remaining:
                r.is_primary = False
                db_session.add(r)
            remaining[0].is_primary = True
            db_session.add(remaining[0])

    db_session.commit()
    log_audit(
        user.id,
        'bank_account_removed',
        'bank_account',
        account_id,
        f'Removed (soft): {label}',
        request,
    )
    create_user_notification(
        user.id,
        'Bank unlinked',
        f'{label} was removed from your profile. Past UPI history may still reference it.',
        'system',
    )
    flash(
        f'Removed {label} from linked accounts.'
        + (' Another account is now primary for UPI.' if was_primary else ''),
        'success',
    )
    return redirect(url_for('bank_accounts'))


def _profile_picture_data_uri_for_export(user) -> str | None:
    """Return a JPEG data URI for embedding in HTML exports (offline-safe)."""
    path = _resolve_profile_picture_path(user)
    if not path:
        return None
    try:
        with open(path, 'rb') as f:
            blob = f.read()
    except OSError:
        return None
    if not blob or len(blob) > 3_000_000:
        return None
    if len(blob) < 2 or blob[:2] != b'\xff\xd8':
        return None
    try:
        return 'data:image/jpeg;base64,' + base64.b64encode(blob).decode('ascii')
    except (OSError, ValueError):
        return None


def _resolve_profile_picture_path(user) -> str | None:
    """Filesystem path for user's stored profile JPEG, or None."""
    if not user or not getattr(user, 'profile_picture', None):
        return None
    raw = str(user.profile_picture).strip().replace('\\', '/')
    if not raw or '..' in raw:
        return None
    base = os.path.basename(raw)
    if not base.lower().endswith(('.jpg', '.jpeg')):
        return None
    uid = int(user.id)
    if not base.startswith(f'u{uid}_'):
        return None
    candidates: list[str] = []
    seen: set[str] = set()

    def _add(p: str) -> None:
        try:
            n = os.path.normpath(os.path.abspath(p))
        except OSError:
            return
        if n not in seen:
            seen.add(n)
            candidates.append(n)

    _add(os.path.join(PROFILE_UPLOAD_DIR, base))
    if raw != base:
        _add(os.path.join(app.instance_path, raw.lstrip('/')))
    try:
        inst = os.path.abspath(app.instance_path)
        _add(os.path.join(inst, 'uploads', 'profile_pics', base))
    except OSError:
        pass
    for path in candidates:
        if os.path.isfile(path):
            return path
    return None


@app.route('/account/avatar')
@login_required
def account_avatar():
    """Serve the signed-in user's profile photo (session-only; not a public static URL)."""
    user = get_current_user()
    path = _resolve_profile_picture_path(user)
    if not path:
        abort(404)
    resp = send_file(path, mimetype='image/jpeg', conditional=True)
    # Cache per-user avatar bytes between page navigations; URL version param busts cache on change.
    resp.headers['Cache-Control'] = 'private, max-age=604800, stale-while-revalidate=86400'
    resp.headers['X-Content-Type-Options'] = 'nosniff'
    resp.headers['Content-Disposition'] = 'inline'
    return resp


@app.route('/profile', methods=['GET', 'POST'])
@login_required
def profile():
    """User profile management"""
    user = get_current_user()
    
    if request.method == 'POST':
        nickname, nick_err = validated_nickname_from_form(request.form.get('nickname'))
        if nick_err:
            flash(nick_err, 'error')
            return redirect(url_for('profile'))

        if request.form.get('remove_profile_picture'):
            delete_stored_profile_file(user.id, user.profile_picture, PROFILE_UPLOAD_DIR)
            user.profile_picture = None
        else:
            pic = request.files.get('profile_picture')
            if pic and pic.filename:
                rel, pic_err = process_profile_upload(pic, user.id, PROFILE_UPLOAD_DIR)
                if pic_err:
                    flash(pic_err, 'error')
                    return redirect(url_for('profile'))
                if rel:
                    delete_stored_profile_file(user.id, user.profile_picture, PROFILE_UPLOAD_DIR)
                    user.profile_picture = rel

        user.full_name = request.form.get('full_name', '').strip() or user.full_name
        user.nickname = nickname
        raw_age = request.form.get('age')
        if raw_age is not None and str(raw_age).strip() != '':
            try:
                user.age = int(raw_age)
            except (ValueError, TypeError):
                flash('Please enter a valid age (1–120) or leave it blank.', 'error')
                return redirect(url_for('profile'))
        user.gender = normalize_user_gender(request.form.get('gender'))
        user.preferred_currency = request.form.get('preferred_currency', 'INR')
        _tm = (request.form.get('theme_mode') or 'light').strip().lower()
        user.theme_mode = 'dark' if _tm == 'dark' else 'light'
        user.language = request.form.get('language', 'en')

        db_session.commit()
        
        log_audit(user.id, 'profile_updated', 'user', user.id, request_obj=request)
        flash('Profile updated successfully!', 'success')
        return redirect(url_for('profile'))

    linked_profiles = (
        db_session.query(User)
        .filter(User.email == user.email)
        .order_by(User.id.asc())
        .all()
    )
    switchable_profiles = [u for u in linked_profiles if u.id != user.id]
    return render_template(
        'profile.html',
        user=user,
        switchable_profiles=switchable_profiles,
    )


@app.route('/profile/theme-mode', methods=['POST'])
@login_required
def profile_theme_mode():
    """Persist theme from navbar toggle so it matches account settings (same as profile)."""
    user = get_current_user()
    if not user:
        return jsonify(ok=False, error='auth'), 401
    payload = request.get_json(silent=True) or {}
    raw = (payload.get('theme_mode') or request.form.get('theme_mode') or '').strip().lower()
    if raw not in ('light', 'dark'):
        return jsonify(ok=False, error='invalid'), 400
    user.theme_mode = raw
    db_session.commit()
    return jsonify(ok=True, theme_mode=raw)


@app.route('/profile/switch-account/<int:target_user_id>', methods=['GET', 'POST'])
@login_required
def switch_linked_account(target_user_id):
    """Switch active session between profiles that share the same email identity."""
    current = get_current_user()
    if not current:
        return redirect(url_for('login'))

    target = db_session.query(User).filter_by(id=target_user_id).first()
    if not target:
        flash('Selected account was not found.', 'error')
        return redirect(url_for('profile'))
    if (target.email or '').strip().lower() != (current.email or '').strip().lower():
        flash('You can only switch to profiles linked to the same email.', 'error')
        return redirect(url_for('profile'))
    if target.id == current.id:
        return redirect(url_for('profile'))

    log_audit(
        current.id,
        'account_switch_out',
        'user',
        target.id,
        details=f'Switched to linked profile: {target.email} ({target.account_type.value})',
        request_obj=request,
    )
    target_type_label = (
        target.account_type.value.title() if getattr(target, 'account_type', None) else 'Account'
    )
    switch_message = (
        f"Switched successfully. You are now in your {target_type_label} account as "
        f"{user_greeting_name(target)}."
    )
    return finalize_login_session(
        target,
        target.email,
        remember_device=False,
        welcome_message=switch_message,
    )


@app.route('/profile/delete-account', methods=['POST'])
@login_required
def delete_account():
    """Delete currently logged-in account permanently after password + confirmation."""
    user = get_current_user()
    if not user:
        return redirect(url_for('login'))

    confirm = (request.form.get('delete_account_confirm') or '').strip()
    password = request.form.get('delete_account_password') or ''
    if confirm != '1':
        flash('Please confirm account deletion before continuing.', 'error')
        return redirect(url_for('profile'))
    if not _password_matches_linked_identity(user, password):
        flash('Incorrect password. Account was not deleted.', 'error')
        return redirect(url_for('profile'))

    ok, err = _delete_account_and_cleanup(user)
    if not ok:
        flash(err, 'error')
        return redirect(url_for('profile'))

    session.clear()
    return redirect(url_for('login'))


def _totp_provisioning_uri(user: User) -> str:
    return pyotp.TOTP(user.two_factor_secret).provisioning_uri(
        name=user.email,
        issuer_name='FinWise_AI',
    )


def _delete_account_and_cleanup(user: User) -> tuple[bool, str]:
    """Permanently delete the user account and unlink dependent references safely."""
    try:
        linked_ids_before = [
            int(r[0])
            for r in (
                db_session.query(User.id)
                .filter(User.email == user.email)
                .order_by(User.id.asc())
                .all()
            )
        ]

        # Parent deletion should not delete child profiles; unlink them.
        db_session.query(User).filter(User.parent_id == user.id).update(
            {User.parent_id: None},
            synchronize_session=False,
        )
        # Keep historical transactions that reference this user as counterparty.
        db_session.query(Transaction).filter(
            Transaction.counterparty_user_id == user.id
        ).update({Transaction.counterparty_user_id: None}, synchronize_session=False)
        # Approval rows can still reference user id directly; remove them explicitly.
        db_session.query(ApprovalRequest).filter(
            or_(ApprovalRequest.child_id == user.id, ApprovalRequest.parent_id == user.id)
        ).delete(synchronize_session=False)
        # Remove active session rows for this user.
        db_session.query(UserSession).filter(UserSession.user_id == user.id).delete(
            synchronize_session=False
        )
        db_session.delete(user)

        db_session.flush()

        # Strict safety: when multiple profiles share one email, only current profile can be removed.
        linked_ids_after = [
            int(r[0])
            for r in (
                db_session.query(User.id)
                .filter(User.email == user.email)
                .order_by(User.id.asc())
                .all()
            )
        ]
        if len(linked_ids_before) > 1:
            expected_after = [i for i in linked_ids_before if i != int(user.id)]
            if linked_ids_after != expected_after:
                db_session.rollback()
                return False, 'Safety check failed while deleting account. No profiles were removed.'

        db_session.commit()
        return True, ''
    except Exception:
        db_session.rollback()
        return False, 'Could not delete account right now. Please try again.'


def _password_matches_linked_identity(user: User, password: str) -> bool:
    """
    Accept password when it matches the current profile OR any profile sharing
    the same email identity (keeps behavior aligned with dual-account login).
    """
    pwd = password or ''
    if not user or not pwd:
        return False
    try:
        if check_password_hash(user.password_hash, pwd):
            return True
    except Exception:
        pass
    try:
        linked = db_session.query(User).filter(User.email == user.email).all()
    except Exception:
        linked = []
    for u in linked:
        try:
            if u and u.password_hash and check_password_hash(u.password_hash, pwd):
                return True
        except Exception:
            continue
    return False


def _qr_data_uri_for_totp(uri: str) -> str:
    buf = io.BytesIO()
    img = qrcode.make(uri, box_size=5, border=2)
    img.save(buf, format='PNG')
    return 'data:image/png;base64,' + base64.b64encode(buf.getvalue()).decode('ascii')


@app.route('/security/2fa', methods=['GET', 'POST'])
@login_required
def security_2fa():
    """Google Authenticator setup: generate secret, QR, confirm TOTP; disable with password + TOTP."""
    user = get_current_user()
    if request.method == 'POST':
        action = (request.form.get('action') or '').strip()
        if action == 'start_setup':
            if user.two_factor_enabled:
                flash('Two-factor authentication is already on.', 'info')
                return redirect(url_for('security_2fa'))
            user.two_factor_secret = pyotp.random_base32()
            user.two_factor_enabled = False
            db_session.commit()
            flash('Scan the QR with Google Authenticator, then enter the 6-digit code below.', 'info')
            return redirect(url_for('security_2fa'))
        if action == 'confirm_setup':
            code = (request.form.get('totp_code') or '').strip().replace(' ', '')
            if not user.two_factor_secret:
                flash('Start setup first.', 'warning')
                return redirect(url_for('security_2fa'))
            if not pyotp.TOTP(user.two_factor_secret).verify(code, valid_window=1):
                flash('Invalid OTP.', 'error')
                return redirect(url_for('security_2fa'))
            user.two_factor_enabled = True
            db_session.commit()
            log_audit(user.id, '2fa_enabled', 'user', user.id, request_obj=request)
            flash('Two-factor authentication enabled.', 'success')
            return redirect(url_for('security_2fa'))
        if action == 'disable':
            pwd = request.form.get('password') or ''
            code = (request.form.get('totp_code') or '').strip().replace(' ', '')
            if not check_password_hash(user.password_hash, pwd):
                flash('Wrong password.', 'error')
                return redirect(url_for('security_2fa'))
            if not user.two_factor_secret or not pyotp.TOTP(user.two_factor_secret).verify(code, valid_window=1):
                flash('Invalid authenticator code.', 'error')
                return redirect(url_for('security_2fa'))
            user.two_factor_enabled = False
            user.two_factor_secret = None
            _clear_user_login_otp(user)
            db_session.commit()
            log_audit(user.id, '2fa_disabled', 'user', user.id, request_obj=request)
            flash('2FA disabled.', 'info')
            return redirect(url_for('security_2fa'))
        return redirect(url_for('security_2fa'))

    qr_b64 = None
    provisioning_uri = None
    if user.two_factor_secret and not user.two_factor_enabled:
        provisioning_uri = _totp_provisioning_uri(user)
        qr_b64 = _qr_data_uri_for_totp(provisioning_uri)
    return render_template(
        'security_2fa.html',
        user=user,
        qr_b64=qr_b64,
        provisioning_uri=provisioning_uri,
    )


@app.route('/children')
@login_required
@parent_required
def children():
    """Manage child accounts"""
    user = get_current_user()
    _prune_child_audit_logs_older_than_hours(24, parent_user_id=user.id)
    try:
        children_list = db_session.query(User).filter_by(parent_id=user.id).all() or []
    except Exception:
        children_list = []
    return render_template('children.html', user=user, children=children_list)

@app.route('/children/add', methods=['GET', 'POST'])
@login_required
@parent_required
def add_child():
    """Add a child account"""
    user = get_current_user()
    
    if request.method == 'POST':
        email = request.form.get('email', '').strip().lower()
        password = request.form.get('password', '')
        full_name = request.form.get('full_name', '').strip()
        age = request.form.get('age')
        
        if len(password) < 8:
            flash('Password must be at least 8 characters long.', 'error')
            return render_template('add_child.html', user=user)
        
        if db_session.query(User).filter_by(email=email).first():
            flash('Email already registered.', 'error')
            return render_template('add_child.html', user=user)
        
        child = User(
            email=email,
            password_hash=generate_password_hash(password),
            full_name=full_name,
            account_type=AccountType.CHILD,
            role='user',
            parent_id=user.id,
            age=int(age) if age else None
        )
        
        db_session.add(child)
        db_session.commit()

        try:
            ch = db_session.query(User).filter_by(id=child.id).first()
            if ch:
                _sync_parent_banking_links_into_child(user, ch)
                db_session.commit()
        except Exception:
            db_session.rollback()
            flash(
                'Child account was created, but copying your linked UPI to the child failed. '
                'They can still use your linked banks; you may re-save UPI on the parent profile and add the child again if needed.',
                'warning',
            )
            log_audit(user.id, 'child_added', 'user', child.id, f'Child: {email} (UPI copy failed)', request)
            return redirect(url_for('children'))

        log_audit(user.id, 'child_added', 'user', child.id, f'Child: {email}', request)
        flash(
            'Child account created. They can use your linked bank accounts and UPI on Pay via UPI — '
            'no separate bank or UPI linking is required.',
            'success',
        )
        return redirect(url_for('children'))
    
    return render_template('add_child.html', user=user)


@app.route('/children/<int:child_id>/remove', methods=['POST'])
@login_required
@parent_required
def remove_child(child_id):
    """Permanently remove a linked child account (parent only)."""
    user = get_current_user()
    ok, err = _delete_child_account_for_parent(user, child_id)
    if ok:
        log_audit(
            user.id,
            'child_removed',
            'user',
            child_id,
            'Child account removed from family',
            request,
        )
        flash('Child account has been removed.', 'success')
    else:
        flash(err, 'error')
    return redirect(url_for('children'))


@app.route('/children/<int:child_id>/view')
@login_required
@parent_required
def view_child_account(child_id):
    """Parent switches session context to a linked child account for direct view."""
    parent = get_current_user()
    child = (
        db_session.query(User)
        .filter_by(id=child_id, parent_id=parent.id, account_type=AccountType.CHILD)
        .first()
    )
    if not child:
        flash('Child account not found.', 'error')
        return redirect(url_for('children'))

    session['parent_view_parent_id'] = parent.id
    session['parent_view_child_id'] = child.id
    session['user_id'] = child.id
    session['account_type'] = child.account_type.value
    log_audit(
        parent.id,
        'parent_view_child',
        'user',
        child.id,
        details=f'Parent entered child view: {child.email}',
        request_obj=request,
    )
    flash(
        f'Viewing child account: {user_greeting_name(child)}. '
        'Use "Back to Parent" to return.',
        'info',
    )
    open_view = (request.args.get('view') or '').strip().lower()
    if open_view == 'dashboard':
        return redirect(url_for('dashboard'))
    return redirect(url_for('dashboard', section='transactions', start_day=1) + '#recent-transactions')


@app.route('/children/<int:child_id>/activity')
@login_required
@parent_required
def child_activity(child_id):
    """Parent view of one child's full application actions."""
    parent = get_current_user()
    child = (
        db_session.query(User)
        .filter_by(id=child_id, parent_id=parent.id, account_type=AccountType.CHILD)
        .first()
    )
    if not child:
        flash('Child account not found.', 'error')
        return redirect(url_for('children'))

    _prune_child_audit_logs_older_than_hours(24, child_user_id=child.id, parent_user_id=parent.id)

    rows = (
        db_session.query(AuditLog)
        .filter(AuditLog.user_id == child.id)
        .order_by(AuditLog.created_at.desc())
        .all()
        or []
    )

    activity_rows = []
    for row in rows:
        action_raw = (row.action or '').strip()
        action_pretty = action_raw.replace('_', ' ').title() if action_raw else 'Action'
        activity_rows.append(
            {
                'when': _format_ist_datetime(row.created_at) or '—',
                'action': action_pretty,
                'details': (row.details or '').strip() or '—',
                'resource': (
                    f"{(row.resource_type or '').strip()} #{row.resource_id}"
                    if row.resource_type and row.resource_id
                    else ((row.resource_type or '').strip() or '—')
                ),
            }
        )

    return render_template(
        'child_activity.html',
        child=child,
        activity_rows=activity_rows,
    )


@app.route('/children/view/exit')
@login_required
def exit_child_account_view():
    """Return from child-view mode back to parent account."""
    if not is_parent_child_view_mode():
        return redirect_to_user_home()
    parent_id = session.get('parent_view_parent_id')
    child_id = session.get('parent_view_child_id')
    parent = db_session.query(User).filter_by(id=parent_id).first()
    if not parent or parent.account_type != AccountType.PARENT:
        session.pop('parent_view_parent_id', None)
        session.pop('parent_view_child_id', None)
        session.clear()
        return redirect(url_for('login'))

    session['user_id'] = parent.id
    session['account_type'] = parent.account_type.value
    session.pop('parent_view_parent_id', None)
    session.pop('parent_view_child_id', None)
    log_audit(
        parent.id,
        'parent_exit_child_view',
        'user',
        child_id,
        details='Parent returned from child view',
        request_obj=request,
    )
    flash('Returned to parent account.', 'success')
    return redirect(url_for('children'))


@app.route('/map')
@login_required
def map_view():
    """Transaction location map view"""
    user = get_current_user()
    
    # Get transactions with location data
    if user.account_type == AccountType.PARENT:
        child_ids = [c.id for c in (user.children or []) if c and hasattr(c, 'id')]
        user_ids = [user.id] + child_ids
        try:
            transactions = db_session.query(Transaction).filter(
                Transaction.user_id.in_(user_ids),
                Transaction.location_lat.isnot(None),
                Transaction.location_lng.isnot(None)
            ).order_by(Transaction.date.desc()).limit(100).all() or []
        except Exception:
            transactions = []
    else:
        try:
            transactions = db_session.query(Transaction).filter(
                Transaction.user_id == user.id,
                Transaction.location_lat.isnot(None),
                Transaction.location_lng.isnot(None)
            ).order_by(Transaction.date.desc()).limit(100).all() or []
        except Exception:
            transactions = []
    
    return render_template('map.html', user=user, transactions=transactions, 
                         google_maps_api_key=GOOGLE_MAPS_API_KEY)

def _transactions_for_book_date_range(user, start_d: date, end_exclusive_d: date):
    """
    Transactions with book date in [start_d, end_exclusive_d), same family rules as the HTML sheet.
    Parents include linked children; other account types use the signed-in user only.
    """
    transactions = []
    try:
        if user.account_type == AccountType.PARENT:
            child_ids = [c.id for c in (user.children or []) if c and hasattr(c, 'id')]
            user_ids = [user.id] + child_ids
            transactions = db_session.query(Transaction).filter(
                Transaction.user_id.in_(user_ids),
                Transaction.date >= start_d,
                Transaction.date < end_exclusive_d,
            ).order_by(Transaction.date.desc()).all() or []
        else:
            transactions = db_session.query(Transaction).filter(
                Transaction.user_id == user.id,
                Transaction.date >= start_d,
                Transaction.date < end_exclusive_d,
            ).order_by(Transaction.date.desc()).all() or []
    except Exception:
        transactions = []
    return transactions


def _parse_transaction_sheet_export_request(req) -> tuple[date | None, date | None, str | None, str | None, str | None, str | None]:
    """
    Parse GET params for export_transaction_sheet.
    Returns (start_d, end_exclusive, report_label, range_label, filename_stem, error_message).
    When error_message is set, other return values are None (except possibly partials unused).
    """
    ist = datetime.now(_ist_tzinfo())
    today = ist.date()
    period = (req.args.get('period') or '').strip().lower()

    if not period:
        start_d, end_ex = _ist_current_month_book_date_range()
        last_book = end_ex - timedelta(days=1)
        label = start_d.strftime('%B %Y')
        rng = f'{start_d.isoformat()} – {last_book.isoformat()}'
        stem = f'transactions_{start_d.strftime("%b_%Y")}'
        return start_d, end_ex, label, rng, stem, None

    if period == 'month':
        try:
            y = int(req.args.get('year', ist.year))
            m = int(req.args.get('month', ist.month))
        except (TypeError, ValueError):
            return None, None, None, None, None, 'Enter a valid year and month for the report.'
        if m < 1 or m > 12:
            return None, None, None, None, None, 'Month must be between 1 and 12.'
        if y < 2000 or y > today.year + 1:
            return None, None, None, None, None, 'Year is out of the allowed range.'
        start_d, end_ex = _ist_calendar_month_range(y, m)
        last_book = end_ex - timedelta(days=1)
        label = date(y, m, 1).strftime('%B %Y')
        rng = f'{start_d.isoformat()} – {last_book.isoformat()}'
        stem = f'transactions_{start_d.strftime("%b_%Y")}'
        return start_d, end_ex, label, rng, stem, None

    if period == 'year':
        try:
            y = int(req.args.get('year', ist.year))
        except (TypeError, ValueError):
            return None, None, None, None, None, 'Enter a valid calendar year.'
        if y < 2000 or y > today.year + 1:
            return None, None, None, None, None, 'Year is out of the allowed range.'
        start_d = date(y, 1, 1)
        end_ex = date(y + 1, 1, 1)
        label = f'Calendar year {y}'
        rng = f'{start_d.isoformat()} – {(end_ex - timedelta(days=1)).isoformat()}'
        stem = f'transactions_Y{y}'
        return start_d, end_ex, label, rng, stem, None

    if period == 'range':
        raw_from = (req.args.get('date_from') or '').strip()
        raw_to = (req.args.get('date_to') or '').strip()
        if not raw_from or not raw_to:
            return None, None, None, None, None, 'Choose both a start date and an end date.'
        try:
            d_from = date.fromisoformat(raw_from[:10])
            d_to = date.fromisoformat(raw_to[:10])
        except ValueError:
            return None, None, None, None, None, 'Dates must be in YYYY-MM-DD format.'
        if d_from > d_to:
            return None, None, None, None, None, 'Start date must be on or before end date.'
        if (d_to - d_from).days > _TRANSACTION_SHEET_MAX_RANGE_DAYS:
            return (
                None,
                None,
                None,
                None,
                None,
                f'Custom range cannot exceed {_TRANSACTION_SHEET_MAX_RANGE_DAYS} days.',
            )
        start_d = d_from
        end_ex = d_to + timedelta(days=1)
        label = 'Selected date range'
        rng = f'{d_from.isoformat()} – {d_to.isoformat()}'
        stem = f'transactions_{d_from.strftime("%Y%m%d")}_{d_to.strftime("%Y%m%d")}'
        return start_d, end_ex, label, rng, stem, None

    return None, None, None, None, None, 'Unknown report period. Use month, year, or range.'


@app.route('/reports/transactions')
@login_required
def transaction_report_options():
    """Choose calendar month, full year, or custom dates before downloading the HTML transaction sheet."""
    ist = datetime.now(_ist_tzinfo())
    cy = ist.year
    years = list(range(cy - 9, cy + 2))
    months = [(m, date(2000, m, 1).strftime('%B')) for m in range(1, 13)]
    return render_template(
        'transaction_report_options.html',
        report_years=years,
        report_months=months,
        default_year=cy,
        default_month=ist.month,
    )


@app.route('/export/transactions/spft-sheet.html')
@login_required
def export_transaction_sheet():
    """
    Downloadable styled HTML transaction report (book dates, categorized rows).

    Query (optional): default = current IST calendar month.
    - ``?period=month&year=YYYY&month=M`` — single calendar month (1–12).
    - ``?period=year&year=YYYY`` — 1 Jan through 31 Dec of that year.
    - ``?period=range&date_from=YYYY-MM-DD&date_to=YYYY-MM-DD`` — inclusive book dates (max span capped).

    Opens in any browser; includes Copy visible (TSV) for spreadsheets.
    """
    user = get_current_user()
    start_d, end_ex, report_label, range_label, fname_stem, err = _parse_transaction_sheet_export_request(request)
    if err:
        flash(err, 'error')
        return redirect(url_for('transaction_report_options'))

    transactions = _transactions_for_book_date_range(user, start_d, end_ex)
    now_ist = datetime.now(_ist_tzinfo())

    rows = []
    total_income = 0.0
    total_expense = 0.0
    for t in transactions:
        if not t or not t.category:
            continue
        try:
            pm = getattr(t, 'payment_method', None) or 'manual'
            upi_disp = (getattr(t, 'upi_id', None) or '') if pm == 'upi' else ''
            recv = getattr(t, 'receiver_name', None) or ''
            ups = getattr(t, 'upi_payment_status', None) or ''
            ts = t.transaction_time.isoformat() if getattr(t, 'transaction_time', None) else ''
            amt = float(t.amount or 0)
            cat_type = (t.category.type if t.category else 'expense') or 'expense'
            if str(cat_type).lower() == 'income':
                total_income += amt
            else:
                total_expense += amt
            rows.append({
                'date': t.date.isoformat() if t.date else '',
                'amount': amt,
                'amount_display': f'{amt:,.2f}',
                'description': (t.description or '')[:500],
                'category': t.category.name if t.category else 'Unknown',
                'cat_type': cat_type,
                'workflow': t.status.value if hasattr(t, 'status') and t.status else 'completed',
                'payment_method': 'UPI' if pm == 'upi' else 'Manual',
                'upi_receiver': upi_disp,
                'receiver_name': recv,
                'upi_status': ups,
                'timestamp_utc': ts,
                'merchant': t.merchant_name or '',
                'location': (t.location_address or '')[:800],
            })
        except Exception as e:
            print(f"Error building sheet row for transaction export: {e}")
            continue

    html = render_template(
        'export_transaction_sheet.html',
        rows=rows,
        month_label=report_label,
        month_range_label=range_label,
        viewer_name=(getattr(user, 'full_name', None) or user.email or 'FinWise_AI user').strip(),
        viewer_initials=user_avatar_initials(user),
        viewer_avatar_data_uri=_profile_picture_data_uri_for_export(user),
        row_count=len(rows),
        total_income=total_income,
        total_expense=total_expense,
        net_total=total_income - total_expense,
        generated_at_display=now_ist.strftime('%d %b %Y, %H:%M IST'),
    )
    safe_stem = ''.join(c if c.isalnum() or c in ('_', '-') else '_' for c in (fname_stem or 'transactions'))
    log_audit(
        user.id,
        'data_exported',
        'transaction',
        None,
        f'HTML transaction sheet: {report_label} ({range_label})',
        request_obj=request,
    )
    fname = f'{safe_stem}_FinWise_AI.html'
    resp = make_response(html)
    resp.headers['Content-Type'] = 'text/html; charset=utf-8'
    resp.headers['Content-Disposition'] = f'attachment; filename="{fname}"'
    return resp


# --- UPI payments (simulated / API-ready) ---

@app.route('/add_upi', methods=['GET', 'POST'])
@app.route('/link_upi', methods=['GET', 'POST'])
@login_required
def add_upi():
    """Save encrypted UPI VPA or open mobile tab; verification via email or SMS."""
    user = get_current_user()
    if _child_banking_read_only(user):
        flash(
            'Your UPI link matches your parent’s account. They manage linking from their profile.',
            'info',
        )
        return redirect(url_for('upi_payment_page'))
    tab = request.args.get('tab') or 'vpa'
    if request.method == 'POST':
        raw = request.form.get('upi_id', '').strip()
        ok, err = validate_upi_id(raw)
        if not ok:
            flash(err, 'error')
            return render_template('upi_link.html', user=user, tab='vpa')
        try:
            user.upi_id_encrypted = encrypt_data(raw)
            user.upi_id_masked = mask_upi_id(raw)
            user.upi_verified = False
            db_session.commit()
            session.pop('upi_link_otp_last_sent', None)
            _, email_ok = issue_upi_link_otp(user)
            if email_ok:
                flash(
                    f'UPI saved as {user.upi_id_masked}. We sent a 6-digit code to {user.email}.',
                    'info',
                )
            else:
                flash(
                    f'UPI saved as {user.upi_id_masked}. Configure SMTP in .env to receive codes by email; '
                    f'check the server console for your dev code.',
                    'warning',
                )
            log_audit(user.id, 'upi_saved', 'user', user.id, details='UPI pending verify', request_obj=request)
            return redirect(url_for('verify_upi'))
        except Exception as e:
            db_session.rollback()
            flash(f'Could not save UPI: {e}', 'error')
    return render_template('upi_link.html', user=user, tab=tab)


@app.route('/add_upi_mobile', methods=['POST'])
@login_required
def add_upi_mobile():
    """Save Indian mobile linked to UPI; send real OTP SMS via Twilio or MSG91."""
    user = get_current_user()
    if _child_banking_read_only(user):
        flash(
            'Mobile for UPI is managed on your parent’s account. You can still pay with their linked banks.',
            'info',
        )
        return redirect(url_for('upi_payment_page'))
    raw = request.form.get('mobile', '').strip()
    ok, e164, err = validate_indian_mobile(raw)
    if not ok:
        flash(err, 'error')
        return render_template('upi_link.html', user=user, tab='mobile')
    try:
        user.upi_mobile_encrypted = encrypt_data(e164)
        user.upi_mobile_masked = mask_mobile(e164)
        user.upi_mobile_verified = False
        db_session.commit()
        session.pop('upi_mobile_otp_last_sent', None)
        d, otp_code = issue_upi_mobile_sms(user, e164)
        parts = []
        if d.get("sms_network"):
            parts.append("SMS sent to your number.")
        if d.get("sms_console"):
            parts.append("SMS: dev/console only — check Flask terminal.")
        if not d.get("sms_network") and not d.get("sms_console") and d.get("sms_error"):
            parts.append(f"SMS: {d['sms_error']}")
        if d.get("email_configured") and d.get("email_ok"):
            parts.append(f"Same code emailed to {user.email}.")
        if d.get("email_configured") and not d.get("email_ok"):
            parts.append("Email delivery failed — check SMTP in .env.")
        if not d.get("email_configured"):
            parts.append("Email: SMTP not set (see terminal for simulated mail).")

        real_ok = bool(d.get("sms_network") or (d.get("email_configured") and d.get("email_ok")))
        if real_ok:
            flash(
                " ".join(parts)
                + " Enter the 6-digit code (inbox / SMS may take a few seconds).",
                "success",
            )
        else:
            flash(
                f"OTP: {otp_code}. "
                + " ".join(parts)
                + " Configure SMS_PROVIDER+Twilio/MSG91 and/or SMTP_USER+SMTP_PASSWORD in .env for live delivery.",
                "warning",
            )
        log_audit(user.id, 'upi_mobile_saved', 'user', user.id, details='pending SMS verify', request_obj=request)
        return redirect(url_for('verify_upi_mobile'))
    except Exception as e:
        db_session.rollback()
        flash(str(e), 'error')
        return render_template('upi_link.html', user=user, tab='mobile')


@app.route('/upi/remove_vpa', methods=['POST'])
@login_required
def remove_upi_vpa():
    """Clear stored VPA (UPI ID) and verification for the current user."""
    user = get_current_user()
    tab = 'vpa'
    try:
        if not user.upi_id_encrypted and not user.upi_id_masked:
            flash('No linked UPI ID to remove.', 'info')
            return redirect(url_for('add_upi', tab=tab))
        user.upi_id_encrypted = None
        user.upi_id_masked = None
        user.upi_verified = False
        db_session.add(user)
        for ch in (
            db_session.query(User)
            .filter_by(parent_id=user.id, account_type=AccountType.CHILD)
            .all()
            or []
        ):
            ch.upi_id_encrypted = None
            ch.upi_id_masked = None
            ch.upi_verified = False
            db_session.add(ch)
        db_session.commit()
        _clear_upi_link_otp(user)
        session.pop('upi_link_otp_last_sent', None)
        log_audit(user.id, 'upi_vpa_removed', 'user', user.id, request_obj=request)
        flash('Linked UPI ID was removed. You can add a new one anytime.', 'success')
    except Exception as e:
        db_session.rollback()
        flash(f'Could not remove UPI ID: {e}', 'error')
    return redirect(url_for('add_upi', tab=tab))


@app.route('/upi/remove_mobile', methods=['POST'])
@login_required
def remove_upi_mobile():
    """Clear stored UPI-linked mobile and verification for the current user."""
    user = get_current_user()
    tab = 'mobile'
    try:
        if not user.upi_mobile_encrypted and not user.upi_mobile_masked:
            flash('No linked mobile number to remove.', 'info')
            return redirect(url_for('add_upi', tab=tab))
        user.upi_mobile_encrypted = None
        user.upi_mobile_masked = None
        user.upi_mobile_verified = False
        db_session.add(user)
        for ch in (
            db_session.query(User)
            .filter_by(parent_id=user.id, account_type=AccountType.CHILD)
            .all()
            or []
        ):
            ch.upi_mobile_encrypted = None
            ch.upi_mobile_masked = None
            ch.upi_mobile_verified = False
            db_session.add(ch)
        db_session.commit()
        _clear_upi_mobile_otp(user)
        session.pop('upi_mobile_otp_last_sent', None)
        log_audit(user.id, 'upi_mobile_removed', 'user', user.id, request_obj=request)
        flash('Linked mobile was removed. You can link a different number anytime.', 'success')
    except Exception as e:
        db_session.rollback()
        flash(f'Could not remove mobile: {e}', 'error')
    return redirect(url_for('add_upi', tab=tab))


@app.route('/verify_upi', methods=['GET', 'POST'])
@app.route('/verify_upi_otp', methods=['GET', 'POST'])
@login_required
def verify_upi():
    """OTP verification for linked UPI VPA (hashed in DB)."""
    user = get_current_user()
    db_session.refresh(user)
    if not user.upi_id_encrypted:
        flash('Add a UPI ID first.', 'warning')
        return redirect(url_for('add_upi'))
    if request.method == 'POST':
        otp = request.form.get('otp', '').strip()
        ok, err_msg = verify_upi_link_otp_code(user, otp)
        if not ok:
            flash(err_msg, 'error')
            return render_template(
                'upi_verify.html',
                user=user,
                masked=user.upi_id_masked,
                otp_expires_iso=user.upi_link_otp_expires_at.isoformat() if user.upi_link_otp_expires_at else None,
            )
        session.pop('upi_link_otp_last_sent', None)
        create_user_notification(user.id, 'UPI verified', 'Your UPI ID is verified in FinWise_AI.', 'upi')
        log_audit(user.id, 'upi_verified', 'user', user.id, request_obj=request)
        _push_parent_banking_to_linked_children(user)
        flash('UPI verified successfully ✅', 'success')
        return redirect(url_for('upi_payment_page'))
    return render_template(
        'upi_verify.html',
        user=user,
        masked=user.upi_id_masked,
        otp_expires_iso=user.upi_link_otp_expires_at.isoformat() if user.upi_link_otp_expires_at else None,
    )


@app.route('/api/upi/verify_link_otp', methods=['POST'])
@login_required
def api_verify_upi_link_otp():
    """Verify UPI link OTP via JSON (for real-time UI without full page reload)."""
    user = get_current_user()
    if not user or not user.upi_id_encrypted:
        return jsonify(ok=False, error='Add a UPI ID first.'), 400
    data = request.get_json(silent=True) or {}
    otp = (data.get('otp') or '').strip()
    if len(otp) != 6 or not otp.isdigit():
        return jsonify(ok=False, error='Enter the 6-digit code.'), 400

    db_session.refresh(user)
    ok, err_msg = verify_upi_link_otp_code(user, otp)
    if not ok:
        return jsonify(ok=False, error=err_msg), 400

    try:
        session.pop('upi_link_otp_last_sent', None)
        create_user_notification(user.id, 'UPI verified', 'Your UPI ID is verified in FinWise_AI.', 'upi')
        log_audit(user.id, 'upi_verified', 'user', user.id, request_obj=request)
        _push_parent_banking_to_linked_children(user)
    except Exception as e:
        db_session.rollback()
        return jsonify(ok=False, error=str(e)), 500

    return jsonify(ok=True, redirect=url_for('upi_payment_page'))


@app.route('/api/upi/resend_link_otp', methods=['POST'])
@login_required
def api_resend_upi_link_otp():
    """Issue a new UPI link OTP (rate-limited)."""
    user = get_current_user()
    if not user or not user.upi_id_encrypted:
        return jsonify(ok=False, error='Add a UPI ID first.'), 400

    now = time.time()
    last = session.get('upi_link_otp_last_sent')
    if last is not None and (now - float(last)) < UPI_OTP_RESEND_SECONDS:
        wait = max(1, int(UPI_OTP_RESEND_SECONDS - (now - float(last))))
        return jsonify(ok=False, error=f'Please wait {wait}s before requesting another code.', cooldown=wait), 429

    try:
        _, email_ok = issue_upi_link_otp(user)
        session['upi_link_otp_last_sent'] = now
    except Exception as e:
        return jsonify(ok=False, error=str(e)), 500

    return jsonify(
        ok=True,
        delivered_via_email=email_ok,
        message='A new code was sent to your email.'
        if email_ok
        else 'New code generated. Check the server console (SMTP not configured).',
    )


@app.route('/verify_upi_mobile', methods=['GET', 'POST'])
@login_required
def verify_upi_mobile():
    """SMS OTP gate for upi_mobile_verified (real SMS via gateway; not NPCI)."""
    user = get_current_user()
    db_session.refresh(user)
    if not user.upi_mobile_encrypted:
        flash('Add your mobile number first.', 'warning')
        return redirect(url_for('add_upi', tab='mobile'))
    if request.method == 'POST':
        otp = request.form.get('otp', '').strip()
        ok, err_msg = verify_upi_mobile_otp_code(user, otp)
        if not ok:
            flash(err_msg, 'error')
            return render_template(
                'upi_verify_mobile.html',
                user=user,
                masked_phone=user.upi_mobile_masked,
                console_sms=is_console_sms_mode(),
                otp_expires_iso=user.upi_mobile_otp_expires_at.isoformat() if user.upi_mobile_otp_expires_at else None,
            )
        session.pop('upi_mobile_otp_last_sent', None)
        create_user_notification(
            user.id, 'Mobile verified', 'Your UPI mobile number is verified in FinWise_AI.', 'upi'
        )
        log_audit(user.id, 'upi_mobile_verified', 'user', user.id, request_obj=request)
        _push_parent_banking_to_linked_children(user)
        flash('Mobile number verified. This confirms SMS delivery to your handset—not bank e-KYC.', 'success')
        return redirect(url_for('upi_payment_page'))
    return render_template(
        'upi_verify_mobile.html',
        user=user,
        masked_phone=user.upi_mobile_masked,
        console_sms=is_console_sms_mode(),
        otp_expires_iso=user.upi_mobile_otp_expires_at.isoformat() if user.upi_mobile_otp_expires_at else None,
    )


@app.route('/api/upi/verify_mobile_otp', methods=['POST'])
@login_required
def api_verify_upi_mobile_otp():
    """Real-time SMS OTP check for mobile linking."""
    user = get_current_user()
    if not user or not user.upi_mobile_encrypted:
        return jsonify(ok=False, error='Add your mobile number first.'), 400
    data = request.get_json(silent=True) or {}
    otp = (data.get('otp') or '').strip()
    if len(otp) != 6 or not otp.isdigit():
        return jsonify(ok=False, error='Enter the 6-digit code from SMS.'), 400

    db_session.refresh(user)
    ok, err_msg = verify_upi_mobile_otp_code(user, otp)
    if not ok:
        return jsonify(ok=False, error=err_msg), 400

    try:
        session.pop('upi_mobile_otp_last_sent', None)
        create_user_notification(
            user.id, 'Mobile verified', 'Your UPI mobile number is verified in FinWise_AI.', 'upi'
        )
        log_audit(user.id, 'upi_mobile_verified', 'user', user.id, request_obj=request)
        _push_parent_banking_to_linked_children(user)
    except Exception as e:
        db_session.rollback()
        return jsonify(ok=False, error=str(e)), 500

    return jsonify(ok=True, redirect=url_for('upi_payment_page'))


@app.route('/api/upi/resend_mobile_otp', methods=['POST'])
@login_required
def api_resend_upi_mobile_otp():
    """Resend SMS OTP (rate-limited)."""
    user = get_current_user()
    if not user or not user.upi_mobile_encrypted:
        return jsonify(ok=False, error='Add your mobile number first.'), 400

    e164 = decrypt_data(user.upi_mobile_encrypted)
    if not e164:
        return jsonify(ok=False, error='Could not read stored mobile. Link again.'), 400

    now = time.time()
    last = session.get('upi_mobile_otp_last_sent')
    if last is not None and (now - float(last)) < UPI_OTP_RESEND_SECONDS:
        wait = max(1, int(UPI_OTP_RESEND_SECONDS - (now - float(last))))
        return jsonify(ok=False, error=f'Wait {wait}s before another SMS.', cooldown=wait), 429

    d, otp_code = issue_upi_mobile_sms(user, e164)
    session['upi_mobile_otp_last_sent'] = now
    real_ok = bool(d.get("sms_network") or (d.get("email_configured") and d.get("email_ok")))
    msg_parts = []
    if d.get("sms_network"):
        msg_parts.append("SMS sent.")
    if d.get("email_configured") and d.get("email_ok"):
        msg_parts.append("Email sent.")
    if d.get("sms_console"):
        msg_parts.append("SMS console/dev.")
    if not d.get("email_configured"):
        msg_parts.append("Email not configured.")

    return jsonify(
        ok=True,
        message=" ".join(msg_parts) or "New code issued.",
        delivery="multi",
        sms_network=d.get("sms_network"),
        email_ok=d.get("email_ok"),
        otp=None if real_ok else otp_code,
    )


@app.route('/upi_payment', methods=['GET'])
@app.route('/send_money', methods=['GET'])
@login_required
def upi_payment_page():
    """Pay via UPI form + instructions."""
    user = get_current_user()
    bank_accounts = _user_active_bank_accounts(user)
    preferred_bank_account_id = None
    raw_bank = request.args.get('bank_account_id', type=int)
    if raw_bank and bank_accounts:
        for b in bank_accounts:
            if b.id == raw_bank:
                preferred_bank_account_id = raw_bank
                break
    receive_collect = None
    if bank_accounts:
        recv_bank = None
        if preferred_bank_account_id:
            for b in bank_accounts:
                if b.id == preferred_bank_account_id:
                    recv_bank = b
                    break
        if recv_bank is None:
            for b in bank_accounts:
                if getattr(b, 'is_primary', False):
                    recv_bank = b
                    break
        if recv_bank is None:
            recv_bank = bank_accounts[0]
        vpa = (getattr(recv_bank, 'spft_upi_vpa', None) or '').strip()
        if vpa:
            payee_display = (user.full_name or (user.email or '').split('@')[0] or 'Me').strip()[:50]
            uri = build_upi_deep_link(vpa, payee_display, None, note='Pay on FinWise_AI')
            receive_collect = {
                'uri': uri,
                'qr_b64': base64.b64encode(qr_png_bytes(uri)).decode('ascii'),
                'vpa': vpa,
                'bank_id': recv_bank.id,
            }
    return render_template(
        'upi_payment.html',
        user=user,
        bank_accounts=bank_accounts,
        has_linked_banks=bool(bank_accounts),
        preferred_bank_account_id=preferred_bank_account_id,
        receive_collect=receive_collect,
    )


@app.route('/api/upi/collect_qr')
@login_required
def api_upi_collect_qr():
    """JSON: PNG base64 + UPI URI for variable-amount collect QR (linked FinWise_AI VPA)."""
    user = get_current_user()
    bank_id = request.args.get('bank_account_id', type=int)
    if not bank_id:
        return jsonify(ok=False, error='bank_account_id required'), 400
    bank = _get_bank_account_for_active_user(bank_id, user)
    if not bank:
        return jsonify(ok=False, error='not_found'), 404
    vpa = (bank.spft_upi_vpa or '').strip()
    if not vpa:
        return jsonify(ok=False, error='no_vpa'), 400
    payee_display = (user.full_name or (user.email or '').split('@')[0] or 'Me').strip()[:50]
    uri = build_upi_deep_link(vpa, payee_display, None, note='Pay on FinWise_AI')
    qr_b64 = base64.b64encode(qr_png_bytes(uri)).decode('ascii')
    return jsonify(ok=True, uri=uri, qr_b64=qr_b64, vpa=vpa)


def _upsert_child_location_ping(user_id: int, status: str) -> None:
    st = (status or 'unknown').strip().lower()
    if st not in ('on', 'denied', 'unavailable', 'unknown'):
        st = 'unknown'
    row = db_session.query(ChildLocationPing).filter_by(user_id=int(user_id)).first()
    now = datetime.utcnow()
    if not row:
        db_session.add(ChildLocationPing(user_id=int(user_id), status=st, updated_at=now))
    else:
        row.status = st
        row.updated_at = now
    db_session.commit()


@app.route('/api/child/location_ping', methods=['POST'])
@login_required
def api_child_location_ping():
    """Child session: report browser geolocation permission outcome (for parent activity view)."""
    user = get_current_user()
    if not user or user.account_type != AccountType.CHILD or is_parent_child_view_mode():
        return jsonify(ok=False, error='child_session_only'), 403
    payload = request.get_json(silent=True) or {}
    status = (payload.get('status') or 'unknown').strip().lower()
    try:
        _upsert_child_location_ping(user.id, status)
    except Exception:
        db_session.rollback()
        return jsonify(ok=False, error='save_failed'), 500
    return jsonify(ok=True)


@app.route('/api/parent/child/<int:child_id>/location_ping')
@login_required
def api_parent_child_location_ping(child_id):
    """Parent: read last reported location permission for a linked child (live polling)."""
    parent = get_current_user()
    if not parent or parent.account_type != AccountType.PARENT:
        return jsonify(ok=False, error='parent_only'), 403
    child = (
        db_session.query(User)
        .filter_by(id=child_id, parent_id=parent.id, account_type=AccountType.CHILD)
        .first()
    )
    if not child:
        return jsonify(ok=False, error='not_found'), 404
    row = db_session.query(ChildLocationPing).filter_by(user_id=child.id).first()
    now = datetime.utcnow()
    if not row:
        return jsonify(
            ok=True,
            status='unknown',
            updated_at=None,
            updated_ago=None,
            label='No data yet — opens when your child uses FinWise_AI with location.',
            stale=True,
        )
    ago = _format_time_ago(row.updated_at, now)
    age_sec = (now - row.updated_at).total_seconds() if row.updated_at else 999999
    stale = age_sec > 180
    st = (row.status or 'unknown').strip().lower()
    if st == 'on' and not stale:
        label = f'Location on (allowed in browser) · updated {ago or "just now"}'
    elif st == 'on' and stale:
        label = f'Was on · last signal {ago or "—"} (child may be offline or tab closed)'
    elif st == 'denied':
        label = f'Location off or blocked · {ago or "—"}'
    elif st == 'unavailable':
        label = f'Could not read location · {ago or "—"}'
    else:
        label = f'Unknown · {ago or "—"}'
    return jsonify(
        ok=True,
        status=st,
        updated_at=row.updated_at.isoformat() if row.updated_at else None,
        updated_ago=ago,
        label=label,
        stale=stale,
    )


@app.route('/enter_pin', methods=['GET', 'POST'])
@login_required
def enter_upi_pin():
    """Create or change 4-digit UPI PIN (hashed). Spec route /enter_pin."""
    user = get_current_user()
    if request.method == 'POST':
        pin = (request.form.get('upi_pin') or '').strip()
        conf = (request.form.get('upi_pin_confirm') or '').strip()
        old = (request.form.get('current_pin') or '').strip()
        if user.upi_pin_hash:
            if not check_password_hash(user.upi_pin_hash, old):
                flash('Current UPI PIN is incorrect.', 'error')
                return redirect(url_for('enter_upi_pin'))
        if len(pin) != 4 or not pin.isdigit():
            flash('UPI PIN must be exactly 4 digits.', 'error')
            return redirect(url_for('enter_upi_pin'))
        if pin != conf:
            flash('New PIN and confirmation do not match.', 'error')
            return redirect(url_for('enter_upi_pin'))
        user.upi_pin_hash = generate_password_hash(pin)
        db_session.add(user)
        db_session.commit()
        _push_parent_banking_to_linked_children(user)
        log_audit(user.id, 'upi_pin_set', 'user', user.id, request_obj=request)
        flash('UPI PIN saved. You can pay without the one-time OTP step.', 'success')
        return redirect(url_for('upi_payment_page'))
    return render_template('enter_pin.html', user=user)


@app.route('/transaction_status/<int:txn_id>')
@login_required
def transaction_status(txn_id: int):
    """JSON status for polling (future mobile clients / PSP callbacks)."""
    user = get_current_user()
    txn = db_session.query(Transaction).filter_by(id=txn_id, user_id=user.id).first()
    if not txn:
        return jsonify(ok=False, error='not_found'), 404
    return jsonify(
        ok=True,
        transaction_id=txn.id,
        upi_payment_status=txn.upi_payment_status or '',
        amount=float(txn.amount or 0),
        payment_method=txn.payment_method or '',
        upi_txn_reference=getattr(txn, 'upi_txn_reference', None) or '',
    )


@app.route('/upi_payment/request_otp', methods=['POST'])
@login_required
def upi_payment_request_otp():
    """Simulated OTP before authorizing payment (demo prints OTP in flash)."""
    user = get_current_user()
    otp_code = generate_otp()
    session[f'upi_pay_otp_{user.id}'] = otp_code
    session[f'upi_pay_otp_expiry_{user.id}'] = datetime.utcnow() + timedelta(minutes=10)
    flash(f'Payment OTP (simulated): {otp_code}', 'info')
    return redirect(url_for('upi_payment_page'))


@app.route('/process_payment', methods=['POST'])
@app.route('/send_money', methods=['POST'])
@login_required
def process_payment():
    """UPI payment: UPI PIN (if set) or legacy OTP; bank ledger when accounts are linked."""
    user = get_current_user()
    try:
        payee_upi = request.form.get('receiver_upi', '').strip()
        payee_name = request.form.get('receiver_name', '').strip() or 'Recipient'
        note = request.form.get('note', '').strip()
        amount = float(request.form.get('amount', 0) or 0)
        otp = request.form.get('payment_otp', '').strip()
        upi_pin = (request.form.get('upi_pin') or '').strip()
        bank_account_id = request.form.get('bank_account_id', type=int)

        ok, err = validate_upi_id(payee_upi)
        if not ok:
            flash(err or 'Invalid UPI ID ⚠️', 'error')
            create_user_notification(user.id, 'UPI payment failed', 'Invalid UPI ID.', 'upi')
            return redirect(url_for('upi_payment_page'))
        if amount <= 0:
            flash('Amount must be greater than zero.', 'error')
            return redirect(url_for('upi_payment_page'))

        banks = _user_active_bank_accounts(user)
        sender_bank = None
        if banks:
            if not bank_account_id:
                flash('Select a bank account to pay from.', 'error')
                return redirect(url_for('upi_payment_page'))
            sender_bank = _get_bank_account_for_active_user(bank_account_id, user)
            if not sender_bank:
                flash('Invalid bank account.', 'error')
                return redirect(url_for('upi_payment_page'))
            if not PaymentService(db_session).check_balance(sender_bank, amount):
                flash('Insufficient balance in the selected account ❌', 'error')
                create_user_notification(
                    user.id, 'UPI payment failed', 'Insufficient balance.', 'upi'
                )
                return redirect(url_for('upi_payment_page'))

        pay_svc = PaymentService(db_session)
        if getattr(user, 'upi_pin_hash', None):
            if not pay_svc.verify_user_pin(user, upi_pin):
                flash('Wrong UPI PIN. Try again.', 'error')
                create_user_notification(user.id, 'UPI payment failed', 'Invalid UPI PIN.', 'upi')
                return redirect(url_for('upi_payment_page'))
        else:
            sto = session.get(f'upi_pay_otp_{user.id}')
            exp = session.get(f'upi_pay_otp_expiry_{user.id}')
            if not sto or not exp or datetime.utcnow() > exp:
                flash('Request a payment OTP first (or set a UPI PIN in settings).', 'warning')
                return redirect(url_for('upi_payment_page'))
            if otp != sto:
                flash('Invalid payment OTP.', 'error')
                create_user_notification(user.id, 'UPI payment failed', 'Invalid OTP entered.', 'upi')
                return redirect(url_for('upi_payment_page'))
            session.pop(f'upi_pay_otp_{user.id}', None)
            session.pop(f'upi_pay_otp_expiry_{user.id}', None)

        ulat, ulng, uaddr = parse_location_from_form(request.form)
        if user.account_type == AccountType.CHILD and (ulat is None or ulng is None):
            flash(
                'Location is required for child UPI transactions. Please allow location access and try again.',
                'error',
            )
            return redirect(url_for('upi_payment_page'))

        cat_hint = suggest_expense_category_for_upi(db_session, user.id, note)
        category = cat_hint if cat_hint else get_or_create_upi_category(user.id)
        masked = mask_upi_id(payee_upi)
        desc = note or f"UPI Payment to {masked}"

        recv_bank = pay_svc.resolve_internal_payee_bank(payee_upi)
        txn_ref = pay_svc.new_reference()

        if recv_bank and not banks:
            flash(
                'This payee uses a FinWise_AI @spft UPI. Link a bank account first to complete the transfer.',
                'warning',
            )
            return redirect(url_for('upi_payment_page'))
        if recv_bank and banks and not sender_bank:
            flash('Select a bank to pay this FinWise_AI user.', 'error')
            return redirect(url_for('upi_payment_page'))

        if child_needs_upi_parent_approval(user, amount):
            if not user.parent_id:
                flash('No parent linked to this child account; UPI payment blocked.', 'error')
                return redirect(url_for('upi_payment_page'))
            appr = ApprovalRequest(
                child_id=user.id,
                parent_id=user.parent_id,
                amount=amount,
                description=desc,
                status=ApprovalStatus.PENDING,
                metadata_json=json.dumps(
                    {
                        'payee_upi': payee_upi,
                        'payee_name': payee_name,
                        'note': note,
                        'category_id': category.id,
                        'bank_account_id': bank_account_id,
                    }
                ),
            )
            db_session.add(appr)
            db_session.flush()
            txn = Transaction(
                date=date.today(),
                amount=amount,
                description=desc,
                category_id=category.id,
                user_id=user.id,
                status=TransactionStatus.PENDING_APPROVAL,
                payment_method='upi',
                upi_id=masked,
                receiver_name=payee_name,
                upi_payment_status='pending',
                merchant_name=payee_name,
                transaction_time=datetime.utcnow(),
                location_lat=ulat,
                location_lng=ulng,
                location_address=uaddr,
                bank_account_id=sender_bank.id if sender_bank else None,
                upi_txn_reference=txn_ref,
                counterparty_user_id=recv_bank.user_id if recv_bank else None,
            )
            txn.approval_request = appr
            appr.transaction = txn
            db_session.add(txn)
            db_session.commit()

            notify_parent_for_child_transaction(user, txn, stage='pending_approval')
            create_user_notification(
                user.id,
                'Request sent',
                f"₹{amount:.2f} UPI is waiting for your parent’s approval. You’ll be notified when they respond.",
                'approval',
            )
            try:
                socketio.emit(
                    'new_approval_request',
                    {
                        'parent_id': user.parent_id,
                        'child_name': user.full_name or user.email,
                        'amount': amount,
                        'request_id': appr.id,
                    },
                    room=f'user_{user.parent_id}',
                )
            except Exception:
                pass
            log_audit(user.id, 'upi_pending_parent', 'transaction', txn.id, request_obj=request)
            flash(
                'Request sent to your parent. You will be notified when they respond.',
                'info',
            )
            return redirect(url_for('child_upi_approval_pending', request_id=appr.id))

        internal = recv_bank is not None
        if sender_bank:
            ok_leg, reason = pay_svc.debit_credit(sender_bank, amount, recv_bank)
            if not ok_leg:
                if reason == 'insufficient':
                    flash('Insufficient balance ❌', 'error')
                    create_user_notification(
                        user.id, 'UPI payment failed', 'Insufficient balance.', 'upi'
                    )
                else:
                    flash('Could not move funds (simulated).', 'error')
                return redirect(url_for('upi_payment_page'))

        provider = SimulatedUpiProvider()
        intent = provider.create_payment_intent(
            payee_upi, payee_name, amount, user.preferred_currency or 'INR', note
        )
        uri = intent['upi_uri']

        initial_upi_status = 'success' if internal else 'pending'
        txn = Transaction(
            date=date.today(),
            amount=amount,
            description=desc,
            category_id=category.id,
            user_id=user.id,
            status=TransactionStatus.COMPLETED,
            payment_method='upi',
            upi_id=masked,
            receiver_name=payee_name,
            upi_payment_status=initial_upi_status,
            merchant_name=payee_name,
            transaction_time=datetime.utcnow(),
            location_lat=ulat,
            location_lng=ulng,
            location_address=uaddr,
            bank_account_id=sender_bank.id if sender_bank else None,
            upi_txn_reference=txn_ref,
            counterparty_user_id=recv_bank.user_id if recv_bank else None,
        )
        db_session.add(txn)
        db_session.commit()
        if initial_upi_status == 'success':
            _sync_saving_goals_for_user(user.id)
            maybe_notify_budget_threshold(user.id, txn.date)
        notify_parent_for_child_transaction(user, txn, stage='recorded')

        if internal and recv_bank:
            create_user_notification(
                recv_bank.user_id,
                'Payment received ✅',
                f"₹{amount:.2f} via UPI from {user.full_name or user.email} (ref {txn_ref}).",
                'upi',
            )
            flash('Payment successful ✅ (FinWise_AI internal transfer)', 'success')
        elif sender_bank:
            flash('Payment successful — amount debited from linked bank (simulated clearing).', 'success')

        if not internal:
            schedule_upi_confirmation(txn.id)
            create_user_notification(
                user.id,
                'UPI payment initiated',
                f'₹{amount:.2f} pending NPCI confirmation (simulated). Ref {txn_ref}.',
                'upi',
            )
        else:
            create_user_notification(
                user.id,
                'UPI payment successful ✅',
                f'₹{amount:.2f} to {masked}. Ref {txn_ref}.',
                'upi',
            )

        log_audit(
            user.id,
            'upi_payment_started',
            'transaction',
            txn.id,
            details=f'uri={uri[:120]} ref={txn_ref}',
            request_obj=request,
        )
        qr_b64 = base64.b64encode(qr_png_bytes(uri)).decode('ascii')
        outcome = 'success' if internal else 'pending'
        return render_template(
            'upi_result.html', user=user, txn=txn, upi_uri=uri, qr_b64=qr_b64, outcome=outcome
        )
    except Exception as e:
        db_session.rollback()
        flash(f'Could not start UPI payment: {e}', 'error')
        return redirect(url_for('upi_payment_page'))


@app.route('/upi_receive', methods=['POST'])
@login_required
def process_upi_receive():
    """Simulated UPI collect: credit linked @spft account, record income, show collect QR (same link)."""
    user = get_current_user()
    try:
        amount = float(request.form.get('amount', 0) or 0)
        note = (request.form.get('receive_note', '') or request.form.get('note', '') or '').strip()
        payer_name = (request.form.get('payer_name', '') or '').strip()
        payer_upi = (request.form.get('payer_upi', '') or '').strip()
        otp = (request.form.get('payment_otp_receive', '') or '').strip()
        upi_pin = (request.form.get('upi_pin_receive', '') or '').strip()
        bank_account_id = request.form.get('bank_account_id_receive', type=int)

        if amount <= 0:
            flash('Amount must be greater than zero.', 'error')
            return redirect(url_for('upi_payment_page'))

        banks = _user_active_bank_accounts(user)
        if not banks:
            flash('Link a bank account first to receive on your FinWise_AI UPI.', 'warning')
            return redirect(url_for('upi_payment_page'))
        if not bank_account_id:
            flash('Select the bank account to credit.', 'error')
            return redirect(url_for('upi_payment_page'))
        recv_bank = _get_bank_account_for_active_user(bank_account_id, user)
        if not recv_bank:
            flash('Invalid bank account.', 'error')
            return redirect(url_for('upi_payment_page'))
        vpa = (recv_bank.spft_upi_vpa or '').strip()
        if not vpa:
            flash('This account has no FinWise_AI UPI. Link or refresh the account.', 'error')
            return redirect(url_for('upi_payment_page'))

        if payer_upi:
            ok, err = validate_upi_id(payer_upi)
            if not ok:
                flash(err or 'Invalid payer UPI ID.', 'error')
                return redirect(url_for('upi_payment_page'))

        pay_svc = PaymentService(db_session)
        if getattr(user, 'upi_pin_hash', None):
            if not pay_svc.verify_user_pin(user, upi_pin):
                flash('Wrong UPI PIN. Try again.', 'error')
                create_user_notification(user.id, 'UPI receive failed', 'Invalid UPI PIN.', 'upi')
                return redirect(url_for('upi_payment_page'))
        else:
            sto = session.get(f'upi_pay_otp_{user.id}')
            exp = session.get(f'upi_pay_otp_expiry_{user.id}')
            if not sto or not exp or datetime.utcnow() > exp:
                flash('Request a payment OTP first (or set a UPI PIN) to authorize receive.', 'warning')
                return redirect(url_for('upi_payment_page'))
            if otp != sto:
                flash('Invalid payment OTP.', 'error')
                create_user_notification(user.id, 'UPI receive failed', 'Invalid OTP.', 'upi')
                return redirect(url_for('upi_payment_page'))
            session.pop(f'upi_pay_otp_{user.id}', None)
            session.pop(f'upi_pay_otp_expiry_{user.id}', None)

        ulat, ulng, uaddr = parse_location_from_form(request.form)
        if user.account_type == AccountType.CHILD and (ulat is None or ulng is None):
            flash(
                'Location is required for child UPI receive entries. Please allow location access and try again.',
                'error',
            )
            return redirect(url_for('upi_payment_page'))

        masked_payer = mask_upi_id(payer_upi) if payer_upi else None
        desc = note
        if not desc:
            if payer_name and masked_payer:
                desc = f"UPI received from {payer_name} ({masked_payer})"
            elif payer_name:
                desc = f"UPI received from {payer_name}"
            elif masked_payer:
                desc = f"UPI received ({masked_payer})"
            else:
                desc = "UPI received (QR / collect)"

        txn_ref = pay_svc.new_reference()
        payee_display = (user.full_name or user.email.split('@')[0] or 'Me').strip()[:50]
        uri = build_upi_deep_link(vpa, payee_display, amount, note=note or desc, txn_ref=txn_ref)

        recv_bank.balance = float(recv_bank.balance or 0) + amount
        db_session.add(recv_bank)

        category = get_or_create_upi_receive_category(user.id)
        txn = Transaction(
            date=date.today(),
            amount=amount,
            description=desc,
            category_id=category.id,
            user_id=user.id,
            status=TransactionStatus.COMPLETED,
            payment_method='upi',
            upi_id=masked_payer,
            receiver_name=payer_name or None,
            merchant_name=payer_name or None,
            upi_payment_status='success',
            transaction_time=datetime.utcnow(),
            location_lat=ulat,
            location_lng=ulng,
            location_address=uaddr,
            bank_account_id=recv_bank.id,
            upi_txn_reference=txn_ref,
        )
        db_session.add(txn)
        db_session.commit()
        _sync_saving_goals_for_user(user.id)
        notify_parent_for_child_transaction(user, txn, stage='recorded')

        create_user_notification(
            user.id,
            'UPI receive recorded',
            f'₹{amount:,.2f} credited to {recv_bank.bank_name}. Ref {txn_ref}.',
            'upi',
        )
        log_audit(
            user.id,
            'upi_receive_recorded',
            'transaction',
            txn.id,
            details=f'vpa={vpa} ref={txn_ref}',
            request_obj=request,
        )
        qr_b64 = base64.b64encode(qr_png_bytes(uri)).decode('ascii')
        flash('Amount received — credited to your linked account (simulated collect).', 'success')
        return render_template(
            'upi_result.html',
            user=user,
            txn=txn,
            upi_uri=uri,
            qr_b64=qr_b64,
            outcome='success',
            receive_mode=True,
        )
    except Exception as e:
        db_session.rollback()
        flash(f'Could not record UPI receive: {e}', 'error')
        return redirect(url_for('upi_payment_page'))


@app.route('/upi_transactions')
@login_required
def upi_transactions():
    """List recent UPI-backed transactions for the family or user."""
    user = get_current_user()
    try:
        if user.account_type == AccountType.PARENT:
            child_ids = [c.id for c in (user.children or []) if c and hasattr(c, 'id')]
            user_ids = [user.id] + child_ids
            rows = (
                db_session.query(Transaction)
                .filter(Transaction.user_id.in_(user_ids), Transaction.payment_method == 'upi')
                .order_by(Transaction.transaction_time.desc())
                .limit(100)
                .all()
            )
        else:
            rows = (
                db_session.query(Transaction)
                .filter_by(user_id=user.id, payment_method='upi')
                .order_by(Transaction.transaction_time.desc())
                .limit(100)
                .all()
            )
    except Exception:
        rows = []
    return render_template('upi_transactions.html', user=user, transactions=rows or [])


@app.route('/approve_payment/<int:request_id>', methods=['POST'])
@login_required
@parent_required
def approve_payment(request_id):
    """Alias for approvals to match /approve_payment spec."""
    return approve_request(request_id)


@app.route('/webhook/upi/confirm', methods=['POST'])
def webhook_upi_confirm():
    """
    Simulated PSP webhook: JSON { "secret", "transaction_id", "status": "success"|"failed" }.
    For production, validate signature from Razorpay/PhonePe instead of shared secret.
    """
    try:
        payload = request.get_json(force=True, silent=True) or {}
        secret = payload.get('secret') or request.headers.get('X-UPI-Webhook-Secret')
        if secret != UPI_WEBHOOK_SECRET:
            return jsonify({'ok': False, 'error': 'unauthorized'}), 401
        txn_id = int(payload.get('transaction_id'))
        status = (payload.get('status') or 'success').lower()
    except Exception:
        return jsonify({'ok': False, 'error': 'bad_request'}), 400

    txn = db_session.query(Transaction).filter_by(id=txn_id).first()
    if not txn or txn.payment_method != 'upi':
        return jsonify({'ok': False, 'error': 'not_found'}), 404

    txn.upi_payment_status = 'success' if status == 'success' else 'failed'
    db_session.add(txn)
    db_session.commit()
    if txn.upi_payment_status == 'success':
        _sync_saving_goals_for_user(txn.user_id)
        maybe_notify_budget_threshold(txn.user_id, txn.date)
    create_user_notification(
        txn.user_id,
        'UPI webhook update',
        f"Transaction {txn_id} marked {txn.upi_payment_status}.",
        'upi',
    )
    try:
        socketio.emit(
            'upi_payment_update',
            {'transaction_id': txn_id, 'status': txn.upi_payment_status},
            room=f'user_{txn.user_id}',
        )
    except Exception:
        pass
    return jsonify({'ok': True, 'transaction_id': txn_id, 'upi_payment_status': txn.upi_payment_status})


# API Routes

@app.route('/api/currency/convert', methods=['POST'])
@login_required
def api_convert_currency():
    """API endpoint for currency conversion"""
    data = request.get_json()
    amount = float(data.get('amount', 0))
    from_currency = data.get('from_currency', 'INR')
    to_currency = data.get('to_currency', 'USD')
    
    converted_amount = convert_currency(amount, from_currency, to_currency)
    rate = get_exchange_rate(from_currency, to_currency)
    
    return jsonify({
        'original_amount': amount,
        'original_currency': from_currency,
        'converted_amount': round(converted_amount, 2),
        'target_currency': to_currency,
        'exchange_rate': round(rate, 4)
    })

@app.route('/api/transactions', methods=['GET'])
@login_required
def api_get_transactions():
    """API endpoint to get transactions"""
    user = get_current_user()
    
    transactions = []
    try:
        if user.account_type == AccountType.PARENT:
            child_ids = [c.id for c in (user.children or []) if c and hasattr(c, 'id')]
            user_ids = [user.id] + child_ids
            transactions = db_session.query(Transaction).filter(
                Transaction.user_id.in_(user_ids)
            ).order_by(Transaction.date.desc()).all() or []
        else:
            transactions = db_session.query(Transaction).filter_by(
                user_id=user.id
            ).order_by(Transaction.date.desc()).all() or []
    except Exception:
        transactions = []
    
    result = []
    for t in transactions:
        if not t or not t.category:
            continue
        result.append({
            'id': t.id,
            'date': t.date.isoformat(),
            'amount': t.amount,
            'description': t.description,
            'category': t.category.name,
            'type': t.category.type,
            'status': t.status.value,
            'merchant': t.merchant_name,
            'payment_method': getattr(t, 'payment_method', 'manual') or 'manual',
            'upi_id': getattr(t, 'upi_id', None),
            'receiver_name': getattr(t, 'receiver_name', None),
            'upi_payment_status': getattr(t, 'upi_payment_status', None),
            'transaction_time': t.transaction_time.isoformat() if getattr(t, 'transaction_time', None) else None,
            'location': {
                'lat': t.location_lat,
                'lng': t.location_lng,
                'address': t.location_address
            }
        })
    
    return jsonify(result)


@app.route('/notifications')
@login_required
def notifications_page():
    """Full-page notification center (replaces navbar dropdown)."""
    user = get_current_user()
    if not user:
        return redirect(url_for('login'))
    # Same behaviour as opening the old dropdown: viewing marks unread as read.
    try:
        unread_rows = (
            db_session.query(Notification)
            .filter(
                Notification.user_id == user.id,
                Notification.is_read == False,
            )
            .all()
        )
        for n in unread_rows:
            n.is_read = True
        if unread_rows:
            db_session.commit()
    except Exception:
        db_session.rollback()
    rows = (
        db_session.query(Notification)
        .filter_by(user_id=user.id)
        .order_by(Notification.created_at.desc())
        .limit(40)
        .all()
    )
    return render_template('notifications.html', user=user, notifications=rows)


@app.route('/notifications/clear', methods=['POST'])
@login_required
def notifications_clear():
    """Delete all notifications for the logged-in user."""
    user = get_current_user()
    if not user:
        return redirect(url_for('login'))
    try:
        (
            db_session.query(Notification)
            .filter(Notification.user_id == user.id)
            .delete(synchronize_session=False)
        )
        db_session.commit()
        flash('All notifications cleared.', 'success')
    except Exception:
        db_session.rollback()
        flash('Could not clear notifications. Please try again.', 'danger')
    return redirect(url_for('notifications_page'))


@app.route('/api/notifications', methods=['GET'])
@login_required
def api_notifications():
    """Recent in-app notifications for the logged-in user."""
    user = get_current_user()
    rows = (
        db_session.query(Notification)
        .filter_by(user_id=user.id)
        .order_by(Notification.created_at.desc())
        .limit(40)
        .all()
    )
    return jsonify(
        [
            {
                'id': n.id,
                'title': n.title,
                'body': n.body,
                'category': n.category,
                'is_read': n.is_read,
                'created_at': n.created_at.isoformat() if n.created_at else '',
            }
            for n in rows
        ]
    )


@app.route('/api/notifications/mark_read', methods=['POST'])
@login_required
def api_notifications_mark_read():
    """Mark notifications read (all unread, or specific ids in JSON body)."""
    user = get_current_user()
    data = request.get_json(silent=True) or {}
    ids = data.get('ids')
    try:
        q = db_session.query(Notification).filter(
            Notification.user_id == user.id,
            Notification.is_read == False,
        )
        if ids and isinstance(ids, list) and all(isinstance(i, int) for i in ids):
            q = q.filter(Notification.id.in_(ids))
        updated = 0
        for n in q.all():
            n.is_read = True
            updated += 1
        if updated:
            db_session.commit()
    except Exception as e:
        db_session.rollback()
        return jsonify(ok=False, error=str(e)), 500
    try:
        unread = (
            db_session.query(Notification)
            .filter_by(user_id=user.id, is_read=False)
            .count()
            or 0
        )
    except Exception:
        unread = 0
    return jsonify(ok=True, marked=updated, unread=int(unread))


@app.route('/api/geocode/reverse', methods=['POST'])
@login_required
def api_reverse_geocode():
    """
    Reverse geocode lat/lng using Google when GOOGLE_MAPS_API_KEY is set.
    Otherwise tells the client to use OpenStreetMap Nominatim in the browser.
    """
    data = request.get_json(silent=True) or {}
    try:
        lat_f = float(data.get('lat'))
        lng_f = float(data.get('lng'))
    except (TypeError, ValueError):
        return jsonify({'ok': False, 'error': 'Invalid coordinates'}), 400

    if not GOOGLE_MAPS_API_KEY:
        return jsonify({'ok': False, 'use_client_fallback': True})

    try:
        resp = requests.get(
            'https://maps.googleapis.com/maps/api/geocode/json',
            params={'latlng': f'{lat_f},{lng_f}', 'key': GOOGLE_MAPS_API_KEY},
            timeout=12,
        )
        payload = resp.json()
        status = payload.get('status')
        if status == 'OK' and payload.get('results'):
            addr = payload['results'][0].get('formatted_address') or ''
            return jsonify({'ok': True, 'address': addr, 'source': 'google'})
        err = payload.get('error_message') or status or 'geocode_failed'
        return jsonify({'ok': False, 'error': err, 'use_client_fallback': True})
    except Exception as ex:
        return jsonify({'ok': False, 'error': str(ex), 'use_client_fallback': True}), 200


@app.route('/api/ai/upi', methods=['GET'])
@login_required
def api_ai_upi():
    """
    Lightweight UPI insights for the AI assistant widget.
    Query param q supports natural phrases like 'spent upi' or 'last 5 upi'.
    """
    user = get_current_user()
    q = (request.args.get('q') or '').strip().lower()

    def scoped_upi_query():
        if user.account_type == AccountType.PARENT:
            child_ids = [c.id for c in (user.children or []) if c and hasattr(c, 'id')]
            user_ids = [user.id] + child_ids
            return db_session.query(Transaction).filter(
                Transaction.user_id.in_(user_ids), Transaction.payment_method == 'upi'
            )
        return db_session.query(Transaction).filter_by(user_id=user.id, payment_method='upi')

    mode_hint = (
        'Personal finance focus — your UPI activity only. '
        if user.account_type == AccountType.INDIVIDUAL
        else (
            'Family overview includes linked children. '
            if user.account_type == AccountType.PARENT
            else 'Suggestions based on your own spending. '
        )
    )

    try:
        if ('last' in q and ('5' in q or 'five' in q)) or ('show last' in q and 'upi' in q):
            rows = (
                scoped_upi_query()
                .order_by(Transaction.transaction_time.desc())
                .limit(5)
                .all()
            )
            if not rows:
                return jsonify({'reply': mode_hint + 'No UPI payments recorded yet.'})
            parts = []
            for t in rows:
                when = t.transaction_time.strftime('%d %b %Y %H:%M') if t.transaction_time else str(t.date)
                parts.append(
                    f"• ₹{t.amount:.2f} on {when} → {t.upi_id or '—'} "
                    f"({t.receiver_name or 'Receiver'}) [{t.upi_payment_status or 'n/a'}]"
                )
            return jsonify({'reply': mode_hint + 'Last UPI payments:\n' + '\n'.join(parts)})

        rows = scoped_upi_query().all()
        total = sum(t.amount for t in rows if transaction_counts_toward_expense_totals(t))
        pending = sum(
            t.amount
            for t in rows
            if t.category
            and t.category.type == 'expense'
            and t.status == TransactionStatus.COMPLETED
            and t.upi_payment_status == 'pending'
        )
        return jsonify(
            {
                'reply': (
                    mode_hint
                    + f"UPI spending (confirmed expense entries): ₹{total:.2f}. "
                    f"Pending bank confirmations (not in totals): ₹{pending:.2f}."
                )
            }
        )
    except Exception as e:
        return jsonify({'reply': f'Could not load UPI insights ({e}).'}), 200


@app.route('/webhook/twilio/sms-status', methods=['POST'])
def twilio_sms_status_webhook():
    """
    Twilio Programmable SMS status callback (e.g. queued, sent, delivered, failed).
    Set env TWILIO_STATUS_CALLBACK_URL to your public base URL + this path.
    """
    form = request.form.to_dict()
    if app.config.get('TWILIO_VALIDATE_WEBHOOK', True):
        try:
            from twilio_integration import validate_twilio_webhook_signature

            sig = request.headers.get('X-Twilio-Signature', '')
            if not validate_twilio_webhook_signature(request.url, form, sig):
                return '', 403
        except Exception:
            return '', 403
    try:
        print(
            "[Twilio SMS status]",
            f"Sid={form.get('MessageSid')}",
            f"Status={form.get('MessageStatus')}",
            f"ErrorCode={form.get('ErrorCode')}",
        )
    except Exception:
        pass
    return '', 204


# Error handlers

@app.errorhandler(404)
def not_found(error):
    return render_template('error.html', error_code=404, error_message='Page not found'), 404

@app.errorhandler(500)
def internal_error(error):
    db_session.rollback()
    return render_template('error.html', error_code=500, error_message='Internal server error'), 500

# Context processor for templates

def _active_user_ids(now_utc: datetime | None = None) -> set[int]:
    now_utc = now_utc or datetime.utcnow()
    active_window_start = now_utc - timedelta(minutes=max(1, ADMIN_ACTIVE_WINDOW_MINUTES))
    auth_actions = {'login', 'admin_login', 'logout', 'admin_logout', 'account_switch_out'}
    recent_auth = (
        db_session.query(AuditLog.user_id, AuditLog.action, AuditLog.created_at, User.email)
        .join(User, User.id == AuditLog.user_id)
        .filter(AuditLog.action.in_(auth_actions))
        .filter(~User.email.like('%@test.local'))
        .order_by(AuditLog.created_at.desc())
        .all()
    )

    latest_per_user = {}
    for user_id, action, created_at, _email in recent_auth:
        if user_id in latest_per_user:
            continue
        latest_per_user[user_id] = (action, created_at)

    active_ids = set()
    for uid, (action, created_at) in latest_per_user.items():
        if not created_at:
            continue
        if created_at < active_window_start:
            continue
        if action in {'login', 'admin_login'}:
            active_ids.add(int(uid))

    # Fallback for users missing audit auth records: recent non-expired sessions.
    if not active_ids:
        rows = (
            db_session.query(UserSession.user_id)
            .join(User, User.id == UserSession.user_id)
            .filter(UserSession.expires_at >= now_utc)
            .filter(UserSession.created_at >= active_window_start)
            .filter(~User.email.like('%@test.local'))
            .distinct()
            .all()
        )
        active_ids = {int(r[0]) for r in rows if r and r[0] is not None}

    return active_ids


def _admin_activity_feed(limit: int | None = 25) -> list[dict]:
    def _parse_ts(ts_raw: str | None):
        if not ts_raw:
            return datetime.min
        s = str(ts_raw).strip()
        if not s:
            return datetime.min
        try:
            # Support both `...Z` and `+00:00`/naive timestamps.
            if s.endswith('Z'):
                s = s[:-1] + '+00:00'
            dt = datetime.fromisoformat(s)
            # Normalize aware timestamps to naive UTC for stable comparisons.
            if dt.tzinfo is not None:
                return dt.astimezone(timezone.utc).replace(tzinfo=None)
            return dt
        except Exception:
            return datetime.min

    logs_query = (
        db_session.query(AuditLog, User)
        .join(User, User.id == AuditLog.user_id)
        .filter(~User.email.like('%@test.local'))
        .order_by(AuditLog.created_at.desc())
    )
    if isinstance(limit, int) and limit > 0:
        logs_query = logs_query.limit(max(5, limit))
    logs = logs_query.all()
    feedback_rows = _read_real_feedback_rows(limit=limit if (isinstance(limit, int) and limit > 0) else None)
    feed = []

    def _to_ist_label(dt_obj: datetime | None) -> str:
        if not dt_obj:
            return ''
        try:
            if dt_obj.tzinfo is None:
                dt_obj = dt_obj.replace(tzinfo=timezone.utc)
            ist_dt = dt_obj.astimezone(_ist_tzinfo())
            return ist_dt.strftime('%Y-%m-%d %H:%M:%S IST')
        except Exception:
            return dt_obj.isoformat()

    for log, user in logs:
        raw_dt = log.created_at
        if raw_dt and raw_dt.tzinfo is None:
            raw_dt = raw_dt.replace(tzinfo=timezone.utc)
        feed.append(
            {
                'id': int(log.id) if getattr(log, 'id', None) is not None else None,
                'ts': raw_dt.isoformat() if raw_dt else '',
                'ts_display': _to_ist_label(raw_dt),
                'event': f"{user_greeting_name(user)} • {log.action.replace('_', ' ')}",
                'meta': log.details or log.resource_type or 'activity',
                'kind': 'audit',
            }
        )
    for fb in feedback_rows:
        fb_ts_raw = fb.get('ts') or ''
        fb_dt = None
        try:
            s = str(fb_ts_raw).strip()
            if s.endswith('Z'):
                s = s[:-1] + '+00:00'
            if s:
                fb_dt = datetime.fromisoformat(s)
        except Exception:
            fb_dt = None
        feed.append(
            {
                'id': None,
                'ts': fb_ts_raw,
                'ts_display': _to_ist_label(fb_dt) if fb_dt else (fb_ts_raw or ''),
                'event': f"New feedback from {fb.get('name') or 'Anonymous'}",
                'meta': (fb.get('message') or '')[:110],
                'kind': 'feedback',
            }
        )
    feed.sort(key=lambda x: _parse_ts(x.get('ts')), reverse=True)
    if isinstance(limit, int) and limit > 0:
        return feed[:limit]
    return feed


def _admin_analytics_payload(start_date_filter: date | None = None, end_date_filter: date | None = None) -> dict:
    user_growth_query = db_session.query(func.date(User.created_at), func.count(User.id)).filter(
        ~User.email.like('%@test.local')
    )
    if start_date_filter:
        user_growth_query = user_growth_query.filter(func.date(User.created_at) >= start_date_filter)
    if end_date_filter:
        user_growth_query = user_growth_query.filter(func.date(User.created_at) <= end_date_filter)
    user_growth_rows = (
        user_growth_query.group_by(func.date(User.created_at)).order_by(func.date(User.created_at).asc()).all()
    )
    user_growth_labels = [str(r[0]) for r in user_growth_rows]
    user_growth_values = [int(r[1] or 0) for r in user_growth_rows]

    tx_query = db_session.query(Transaction.date, func.count(Transaction.id))
    tx_query = tx_query.join(User, User.id == Transaction.user_id).filter(~User.email.like('%@test.local'))
    if start_date_filter:
        tx_query = tx_query.filter(Transaction.date >= start_date_filter)
    if end_date_filter:
        tx_query = tx_query.filter(Transaction.date <= end_date_filter)
    daily_tx_rows = tx_query.group_by(Transaction.date).order_by(Transaction.date.asc()).all()
    daily_tx_labels = [str(r[0]) for r in daily_tx_rows]
    daily_tx_values = [int(r[1] or 0) for r in daily_tx_rows]

    cat_query = (
        db_session.query(Category.name, func.sum(Transaction.amount))
        .join(Transaction, Transaction.category_id == Category.id)
        .join(User, User.id == Transaction.user_id)
        .filter(~User.email.like('%@test.local'))
        .filter(Category.type == 'expense')
    )
    if start_date_filter:
        cat_query = cat_query.filter(Transaction.date >= start_date_filter)
    if end_date_filter:
        cat_query = cat_query.filter(Transaction.date <= end_date_filter)
    cat_rows = cat_query.group_by(Category.name).order_by(func.sum(Transaction.amount).desc()).all()
    category_labels = [str(r[0]) for r in cat_rows]
    category_values = [round(float(r[1] or 0.0), 2) for r in cat_rows]
    return {
        'user_growth_labels': user_growth_labels,
        'user_growth_values': user_growth_values,
        'daily_tx_labels': daily_tx_labels,
        'daily_tx_values': daily_tx_values,
        'category_labels': category_labels,
        'category_values': category_values,
    }


def _format_ist_datetime(dt_obj: datetime | None) -> str | None:
    if not dt_obj:
        return None
    try:
        if dt_obj.tzinfo is None:
            dt_obj = dt_obj.replace(tzinfo=timezone.utc)
        return dt_obj.astimezone(_ist_tzinfo()).strftime('%Y-%m-%d %H:%M:%S')
    except Exception:
        return None


def _format_time_ago(dt_obj: datetime | None, now_utc: datetime | None = None) -> str | None:
    if not dt_obj:
        return None
    try:
        now_utc = now_utc or datetime.utcnow()
        dt_utc = dt_obj
        if dt_utc.tzinfo is not None:
            dt_utc = dt_utc.astimezone(timezone.utc).replace(tzinfo=None)
        delta = now_utc - dt_utc
        seconds = max(0, int(delta.total_seconds()))
        if seconds < 60:
            return 'just now'
        minutes = seconds // 60
        if minutes < 60:
            return f'{minutes} min ago'
        hours = minutes // 60
        if hours < 24:
            return f'{hours} hr ago' if hours == 1 else f'{hours} hrs ago'
        days = hours // 24
        if days < 7:
            return f'{days} day ago' if days == 1 else f'{days} days ago'
        weeks = days // 7
        if weeks < 5:
            return f'{weeks} week ago' if weeks == 1 else f'{weeks} weeks ago'
        months = days // 30
        if months < 12:
            return f'{months} month ago' if months == 1 else f'{months} months ago'
        years = days // 365
        return f'{years} year ago' if years == 1 else f'{years} years ago'
    except Exception:
        return None


def _admin_presence_snapshot(now_utc: datetime | None = None) -> dict[int, dict]:
    now_utc = now_utc or datetime.utcnow()
    active_window_start = now_utc - timedelta(minutes=max(1, ADMIN_ACTIVE_WINDOW_MINUTES))
    auth_actions = {'login', 'admin_login', 'logout', 'admin_logout', 'account_switch_out'}

    seen_subq = (
        db_session.query(AuditLog.user_id.label('uid'), func.max(AuditLog.created_at).label('mx'))
        .group_by(AuditLog.user_id)
        .subquery()
    )
    seen_rows = (
        db_session.query(AuditLog.user_id, AuditLog.created_at)
        .join(seen_subq, and_(AuditLog.user_id == seen_subq.c.uid, AuditLog.created_at == seen_subq.c.mx))
        .all()
    )

    auth_subq = (
        db_session.query(AuditLog.user_id.label('uid'), func.max(AuditLog.created_at).label('mx'))
        .filter(AuditLog.action.in_(auth_actions))
        .group_by(AuditLog.user_id)
        .subquery()
    )
    auth_rows = (
        db_session.query(AuditLog.user_id, AuditLog.action, AuditLog.created_at)
        .join(auth_subq, and_(AuditLog.user_id == auth_subq.c.uid, AuditLog.created_at == auth_subq.c.mx))
        .all()
    )

    snap: dict[int, dict] = {}
    for uid, ts in seen_rows:
        snap[int(uid)] = {
            'last_seen_at': ts,
            'last_auth_at': None,
            'last_auth_action': None,
            'is_active': False,
        }
    for uid, action, ts in auth_rows:
        key = int(uid)
        if key not in snap:
            snap[key] = {
                'last_seen_at': None,
                'last_auth_at': ts,
                'last_auth_action': action,
                'is_active': False,
            }
        else:
            snap[key]['last_auth_at'] = ts
            snap[key]['last_auth_action'] = action
        snap[key]['is_active'] = bool(ts and ts >= active_window_start and action in {'login', 'admin_login'})
    return snap


@app.route('/admin/login', methods=['GET', 'POST'])
def admin_login():
    if session.get('is_admin') and get_current_admin_user():
        return redirect(url_for('admin_dashboard'))
    if request.method == 'POST':
        email = (request.form.get('email') or '').strip().lower()
        password = request.form.get('password') or ''
        admin_user = db_session.query(User).filter_by(email=email).first()
        if (
            not admin_user
            or not is_admin_user(admin_user)
            or not check_password_hash(admin_user.password_hash, password)
            or getattr(admin_user, 'is_active', True) is False
        ):
            flash('Invalid admin credentials.', 'error')
            return render_template('admin/login.html')
        session['is_admin'] = True
        session['admin_user_id'] = admin_user.id
        session['user_id'] = admin_user.id
        session['account_type'] = admin_user.account_type.value if admin_user.account_type else 'parent'
        admin_user.last_login_at = datetime.utcnow()
        db_session.add(admin_user)
        db_session.commit()
        log_audit(
            admin_user.id,
            'admin_login',
            details=f'Admin signed in: {admin_user.email}',
            request_obj=request,
        )
        flash('Admin login successful.', 'success')
        return redirect(url_for('admin_dashboard'))
    return render_template('admin/login.html')


@app.route('/admin/logout')
def admin_logout():
    admin = get_current_admin_user()
    if admin:
        log_audit(admin.id, 'admin_logout', details='Admin signed out', request_obj=request)
    session.pop('is_admin', None)
    session.pop('admin_user_id', None)
    session.pop('user_id', None)
    session.pop('account_type', None)
    return redirect(url_for('login'))


@app.route('/admin')
def admin_panel():
    if session.get('is_admin'):
        return redirect(url_for('admin_dashboard'))
    return redirect(url_for('admin_login'))


@app.route('/admin/dashboard')
@admin_required
def admin_dashboard():
    now_utc = datetime.utcnow()
    active_ids = _active_user_ids(now_utc)
    feedback_rows = _read_real_feedback_rows()
    total_users, total_transactions, _ = _admin_public_stats_aggregates()
    total_feedbacks = len(feedback_rows)
    active_users = len(active_ids)

    start_date_filter = request.args.get('start_date', '').strip()
    end_date_filter = request.args.get('end_date', '').strip()
    parsed_start = None
    parsed_end = None
    try:
        parsed_start = datetime.strptime(start_date_filter, '%Y-%m-%d').date() if start_date_filter else None
    except ValueError:
        parsed_start = None
    try:
        parsed_end = datetime.strptime(end_date_filter, '%Y-%m-%d').date() if end_date_filter else None
    except ValueError:
        parsed_end = None
    analytics = _admin_analytics_payload(parsed_start, parsed_end)

    month_start = date(now_utc.year, now_utc.month, 1)
    top_spending_rows = (
        db_session.query(User.full_name, User.email, func.sum(Transaction.amount))
        .join(Transaction, Transaction.user_id == User.id)
        .join(Category, Category.id == Transaction.category_id)
        .filter(~User.email.like('%@test.local'))
        .filter(Transaction.date >= month_start, Category.type == 'expense')
        .group_by(User.id)
        .having(func.sum(Transaction.amount) >= 50000)
        .order_by(func.sum(Transaction.amount).desc())
        .limit(5)
        .all()
    )
    frequent_rows = (
        db_session.query(User.full_name, User.email, func.count(Transaction.id))
        .join(Transaction, Transaction.user_id == User.id)
        .filter(~User.email.like('%@test.local'))
        .filter(Transaction.date == now_utc.date())
        .group_by(User.id)
        .having(func.count(Transaction.id) >= 8)
        .order_by(func.count(Transaction.id).desc())
        .limit(5)
        .all()
    )
    suspicious_rows = (
        db_session.query(User.full_name, User.email, Transaction.amount, Transaction.date)
        .join(Transaction, Transaction.user_id == User.id)
        .filter(~User.email.like('%@test.local'))
        .filter(Transaction.amount >= 100000)
        .order_by(Transaction.date.desc())
        .limit(5)
        .all()
    )

    return render_template(
        'admin/admin_dashboard.html',
        admin_user=g.admin_user,
        total_users=total_users,
        active_users=active_users,
        total_transactions=total_transactions,
        total_feedbacks=total_feedbacks,
        activity_feed=_admin_activity_feed(50),
        alerts_high_spend=top_spending_rows,
        alerts_frequent=frequent_rows,
        alerts_suspicious=suspicious_rows,
        user_growth_labels=json.dumps(analytics['user_growth_labels']),
        user_growth_values=json.dumps(analytics['user_growth_values']),
        daily_tx_labels=json.dumps(analytics['daily_tx_labels']),
        daily_tx_values=json.dumps(analytics['daily_tx_values']),
        category_labels=json.dumps(analytics['category_labels']),
        category_values=json.dumps(analytics['category_values']),
        chart_start_date=(parsed_start.isoformat() if parsed_start else ''),
        chart_end_date=(parsed_end.isoformat() if parsed_end else ''),
    )


@app.route('/admin/users')
@admin_required
def admin_users():
    q = (request.args.get('q') or '').strip().lower()
    account_type_filter = (request.args.get('type') or 'all').strip().lower()
    status_filter = (request.args.get('status') or 'all').strip().lower()
    now_utc = datetime.utcnow()
    presence = _admin_presence_snapshot(now_utc)
    all_users = (
        db_session.query(User)
        .filter(~User.email.like('%@test.local'))
        .order_by(User.created_at.desc())
        .all()
    )
    rows = []
    for u in all_users:
        type_value = u.account_type.value if u.account_type else 'unknown'
        if account_type_filter == 'admin' and u.role != 'admin':
            continue
        if account_type_filter in {'parent', 'child', 'individual'} and type_value != account_type_filter:
            continue
        if q and q not in (u.email or '').lower() and q not in (u.full_name or '').lower():
            continue
        p = presence.get(int(u.id), {})
        is_active_now = bool(p.get('is_active')) and getattr(u, 'is_active', True)
        status = 'active' if is_active_now else 'inactive'
        if status_filter in {'active', 'inactive'} and status_filter != status:
            continue
        last_tx = (
            db_session.query(Transaction)
            .filter(Transaction.user_id == u.id)
            .order_by(Transaction.transaction_time.desc(), Transaction.date.desc())
            .first()
        )
        last_active_raw = p.get('last_seen_at') or u.last_login_at
        rows.append(
            {
                'id': u.id,
                'name': u.full_name or 'N/A',
                'email': u.email,
                'role': u.role or 'user',
                'account_type': ('admin' if (u.role or '').lower() == 'admin' else type_value),
                'last_active_at': last_active_raw,
                'last_active_at_display': _format_ist_datetime(last_active_raw),
                'last_active_at_ago': _format_time_ago(last_active_raw, now_utc),
                'last_transaction_at': (
                    getattr(last_tx, 'transaction_time', None) or getattr(last_tx, 'date', None)
                ),
                'status': status,
            }
        )

    # Show active users first; within each bucket keep most recently active on top.
    rows.sort(
        key=lambda r: (
            0 if r.get('status') == 'active' else 1,
            -(r.get('last_active_at').timestamp() if r.get('last_active_at') else 0.0),
            -(r.get('id') or 0),
        )
    )

    return render_template(
        'admin/admin_users.html',
        admin_user=g.admin_user,
        users=rows,
        q=q,
        account_type_filter=account_type_filter,
        status_filter=status_filter,
    )


@app.route('/admin/transactions')
@admin_required
def admin_transactions():
    user_id_raw = (request.args.get('user_id') or '').strip()
    min_amount_raw = (request.args.get('min_amount') or '').strip()
    max_amount_raw = (request.args.get('max_amount') or '').strip()
    start_date_raw = (request.args.get('start_date') or '').strip()
    end_date_raw = (request.args.get('end_date') or '').strip()
    export_mode = (request.args.get('export') or '').strip().lower()

    tx_query = (
        db_session.query(Transaction, User, Category)
        .join(User, User.id == Transaction.user_id)
        .outerjoin(Category, Category.id == Transaction.category_id)
        .filter(~User.email.like('%@test.local'))
    )
    if user_id_raw.isdigit():
        tx_query = tx_query.filter(Transaction.user_id == int(user_id_raw))
    try:
        if min_amount_raw:
            tx_query = tx_query.filter(Transaction.amount >= float(min_amount_raw))
    except ValueError:
        pass
    try:
        if max_amount_raw:
            tx_query = tx_query.filter(Transaction.amount <= float(max_amount_raw))
    except ValueError:
        pass
    try:
        if start_date_raw:
            tx_query = tx_query.filter(Transaction.date >= datetime.strptime(start_date_raw, '%Y-%m-%d').date())
        if end_date_raw:
            tx_query = tx_query.filter(Transaction.date <= datetime.strptime(end_date_raw, '%Y-%m-%d').date())
    except ValueError:
        pass

    records = tx_query.order_by(Transaction.date.desc(), Transaction.id.desc()).all()
    rows = []
    for tx, user, cat in records:
        rows.append(
            {
                'id': tx.id,
                'user_name': user.full_name or user.email,
                'email': user.email,
                'amount': float(tx.amount or 0),
                'category': cat.name if cat else 'N/A',
                'date': tx.date,
                'status': (tx.upi_payment_status or (tx.status.value if tx.status else 'completed')),
            }
        )

    if export_mode == 'csv':
        output = io.StringIO()
        writer = csv.writer(output)
        writer.writerow(['Transaction ID', 'User', 'Email', 'Amount', 'Category', 'Date', 'Status'])
        for row in rows:
            writer.writerow(
                [
                    row['id'],
                    row['user_name'],
                    row['email'],
                    f"{row['amount']:.2f}",
                    row['category'],
                    row['date'],
                    row['status'],
                ]
            )
        csv_bytes = output.getvalue().encode('utf-8')
        return send_file(
            io.BytesIO(csv_bytes),
            mimetype='text/csv',
            as_attachment=True,
            download_name='spft_admin_transactions.csv',
        )

    users = (
        db_session.query(User)
        .filter(~User.email.like('%@test.local'))
        .order_by(User.full_name.asc(), User.email.asc())
        .all()
    )
    return render_template(
        'admin/admin_transactions.html',
        admin_user=g.admin_user,
        tx_rows=rows,
        users=users,
        filters={
            'user_id': user_id_raw,
            'min_amount': min_amount_raw,
            'max_amount': max_amount_raw,
            'start_date': start_date_raw,
            'end_date': end_date_raw,
        },
    )


@app.route('/admin/feedback', methods=['GET', 'POST'])
@admin_required
def admin_feedback():
    if request.method == 'POST':
        action = (request.form.get('action') or '').strip().lower()
        feedback_id = (request.form.get('feedback_id') or '').strip()
        if action == 'reply':
            reply_message = (request.form.get('reply_message') or '').strip()
            if not feedback_id:
                flash('Missing feedback reference.', 'error')
                return redirect(url_for('admin_feedback'))
            if len(reply_message) < 3:
                flash('Reply is too short. Please write at least a few words.', 'error')
                return redirect(url_for('admin_feedback'))
            rows = _read_real_feedback_rows(limit=None)
            target = next((r for r in rows if str(r.get('id') or '') == feedback_id), None)
            if not target:
                flash('Feedback entry not found.', 'error')
                return redirect(url_for('admin_feedback'))
            to_email = (target.get('email') or '').strip()
            if not to_email:
                flash('Feedback entry has no valid email.', 'error')
                return redirect(url_for('admin_feedback'))
            sender_name = (getattr(g, 'admin_user', None) and (g.admin_user.full_name or g.admin_user.email)) or 'FinWise_AI Admin'
            subject = 'FinWise_AI Support Response to Your Feedback'
            body = (
                f"Hi {target.get('name') or 'User'},\n\n"
                "Thank you for your feedback on FinWise_AI.\n\n"
                f"Your message:\n{target.get('message') or ''}\n\n"
                f"Admin response:\n{reply_message}\n\n"
                f"Regards,\n{sender_name}\nFinWise_AI Admin Team"
            )
            delivered = send_email(to_email, subject, body)
            replies = _load_feedback_replies()
            replies[feedback_id] = {
                'reply_at': datetime.utcnow().replace(tzinfo=timezone.utc).isoformat(),
                'reply_message': reply_message,
                'delivered': bool(delivered),
                'by': sender_name,
            }
            _save_feedback_replies(replies)
            if delivered:
                flash('Reply email sent successfully.', 'success')
            else:
                flash('Reply saved and email simulated (SMTP not configured).', 'info')
            return redirect(url_for('admin_feedback'))
        if feedback_id:
            resolved = _load_resolved_feedback_ids()
            resolved.add(feedback_id)
            _save_resolved_feedback_ids(resolved)
            flash('Feedback marked as resolved.', 'success')
        return redirect(url_for('admin_feedback'))
    rows = _read_real_feedback_rows(limit=None)
    return render_template('admin/admin_feedback.html', admin_user=g.admin_user, feedback_rows=rows)


@app.route('/admin/activity-feed')
@admin_required
def admin_activity_feed():
    # Force fresh read on each poll/refresh to avoid stale identity-map rows.
    try:
        db_session.expire_all()
    except Exception:
        pass
    limit_raw = (request.args.get('limit') or '').strip()
    limit = None
    if limit_raw.isdigit():
        limit = max(1, int(limit_raw))
    resp = jsonify(
        {
            'items': _admin_activity_feed(limit),
            'generated_at': datetime.utcnow().isoformat(),
        }
    )
    resp.headers['Cache-Control'] = 'no-store, no-cache, must-revalidate, max-age=0'
    resp.headers['Pragma'] = 'no-cache'
    resp.headers['Expires'] = '0'
    return resp


@app.route('/admin/activity/delete', methods=['POST'])
@admin_required
def admin_activity_delete():
    data = request.get_json(silent=True) or {}
    log_id_raw = data.get('id')
    if log_id_raw is None:
        log_id_raw = request.form.get('id')
    try:
        log_id = int(log_id_raw)
    except (TypeError, ValueError):
        return jsonify({'ok': False, 'error': 'invalid_id'}), 400
    row = db_session.query(AuditLog).filter_by(id=log_id).first()
    if not row:
        return jsonify({'ok': False, 'error': 'not_found'}), 404
    try:
        db_session.delete(row)
        db_session.commit()
        return jsonify({'ok': True, 'deleted_id': log_id})
    except Exception as e:
        db_session.rollback()
        return jsonify({'ok': False, 'error': str(e)}), 500


@app.route('/admin/activity/delete-all', methods=['POST'])
@admin_required
def admin_activity_delete_all():
    try:
        deleted = db_session.query(AuditLog).delete(synchronize_session=False) or 0
        db_session.commit()
        return jsonify({'ok': True, 'deleted': int(deleted)})
    except Exception as e:
        db_session.rollback()
        return jsonify({'ok': False, 'error': str(e)}), 500


@app.route('/admin/activity/delete-selected', methods=['POST'])
@admin_required
def admin_activity_delete_selected():
    data = request.get_json(silent=True) or {}
    ids = data.get('ids') if isinstance(data.get('ids'), list) else []
    clean_ids = []
    for x in ids:
        try:
            v = int(x)
            if v > 0:
                clean_ids.append(v)
        except (TypeError, ValueError):
            continue
    clean_ids = sorted(set(clean_ids))
    if not clean_ids:
        return jsonify({'ok': False, 'error': 'no_ids'}), 400
    try:
        deleted = (
            db_session.query(AuditLog)
            .filter(AuditLog.id.in_(clean_ids))
            .delete(synchronize_session=False)
            or 0
        )
        db_session.commit()
        return jsonify({'ok': True, 'deleted': int(deleted)})
    except Exception as e:
        db_session.rollback()
        return jsonify({'ok': False, 'error': str(e)}), 500


@app.route('/admin/analytics')
@admin_required
def admin_analytics():
    start_date_filter = request.args.get('start_date', '').strip()
    end_date_filter = request.args.get('end_date', '').strip()
    parsed_start = None
    parsed_end = None
    try:
        parsed_start = datetime.strptime(start_date_filter, '%Y-%m-%d').date() if start_date_filter else None
    except ValueError:
        parsed_start = None
    try:
        parsed_end = datetime.strptime(end_date_filter, '%Y-%m-%d').date() if end_date_filter else None
    except ValueError:
        parsed_end = None
    analytics = _admin_analytics_payload(parsed_start, parsed_end)
    return render_template(
        'admin/admin_analytics.html',
        admin_user=g.admin_user,
        chart_start_date=(parsed_start.isoformat() if parsed_start else ''),
        chart_end_date=(parsed_end.isoformat() if parsed_end else ''),
        user_growth_labels=json.dumps(analytics['user_growth_labels']),
        user_growth_values=json.dumps(analytics['user_growth_values']),
        daily_tx_labels=json.dumps(analytics['daily_tx_labels']),
        daily_tx_values=json.dumps(analytics['daily_tx_values']),
        category_labels=json.dumps(analytics['category_labels']),
        category_values=json.dumps(analytics['category_values']),
    )


@app.route('/admin/activity')
@admin_required
def admin_activity_page():
    return render_template(
        'admin/admin_activity.html',
        admin_user=g.admin_user,
        activity_feed=_admin_activity_feed(limit=None),
    )

# WebSocket Events

@socketio.on('connect')
def handle_connect():
    """Handle WebSocket connection"""
    with db_safe_session():
        user_id = session.get('user_id')
        if user_id:
            join_room(f'user_{user_id}')
            emit('connected', {'message': 'Connected to FinWise_AI notifications'})

@socketio.on('disconnect')
def handle_disconnect():
    """Handle WebSocket disconnection"""
    with db_safe_session():
        user_id = session.get('user_id')
        if user_id:
            leave_room(f'user_{user_id}')

@socketio.on('request_approval_notification')
def handle_approval_request(data):
    """Notify parent of new approval request"""
    with db_safe_session():
        parent_id = data.get('parent_id')
        if parent_id:
            socketio.emit('new_approval_request', {
                'message': 'New transaction requires your approval',
                'child_name': data.get('child_name'),
                'amount': data.get('amount')
            }, room=f'user_{parent_id}')

@app.context_processor
def inject_user():
    """Inject current user into all templates"""
    try:
        user = get_current_user()
        pending_count = 0
        if user and hasattr(user, 'account_type') and user.account_type == AccountType.PARENT:
            try:
                pending_count = db_session.query(ApprovalRequest).filter_by(
                    parent_id=user.id,
                    status=ApprovalStatus.PENDING
                ).count() or 0
            except Exception:
                pending_count = 0
        unread_notes = 0
        if user:
            try:
                unread_notes = (
                    db_session.query(Notification)
                    .filter_by(user_id=user.id, is_read=False)
                    .count()
                    or 0
                )
            except Exception:
                unread_notes = 0
        spft_goal_nav = None
        if user:
            try:
                refresh_active_goals_for_user(db_session, user.id)
                db_session.commit()
            except Exception:
                db_session.rollback()
            try:
                ag_nav = get_active_goal(db_session, user.id)
                if ag_nav:
                    today_nav = datetime.now(_ist_tzinfo()).date()
                    rem_nav = reminder_payload(ag_nav, today_nav)
                    if rem_nav:
                        spft_goal_nav = {
                            'reminder': True,
                            'remaining': rem_nav['remaining'],
                            'end_pretty': rem_nav['end_pretty'],
                            'days_left': rem_nav['days_left'],
                        }
                    elif ag_nav.status == 'active' and float(
                        ag_nav.saved_amount or 0
                    ) < float(ag_nav.target_amount or 0):
                        spft_goal_nav = {
                            'reminder': False,
                            'remaining': float(ag_nav.target_amount)
                            - float(ag_nav.saved_amount or 0),
                            'pct': progress_pct(
                                float(ag_nav.saved_amount or 0),
                                float(ag_nav.target_amount or 0),
                            ),
                        }
            except Exception:
                spft_goal_nav = None
        nav_switch_target = None
        if user:
            try:
                nav_switch_target = get_nav_switch_target_for_user(user)
            except Exception:
                nav_switch_target = None
        parent_view_mode = is_parent_child_view_mode()
        parent_view_child_name = None
        if parent_view_mode:
            try:
                child_user = db_session.query(User).filter_by(id=session.get('parent_view_child_id')).first()
                if child_user:
                    parent_view_child_name = user_greeting_name(child_user)
            except Exception:
                parent_view_child_name = None
        spft_child_location_guard = bool(
            user
            and getattr(user, 'account_type', None) == AccountType.CHILD
            and not parent_view_mode
        )
        return {
            'current_user_obj': user,
            'greeting_name': user_greeting_name(user) if user else None,
            'avatar_initials': user_avatar_initials(user) if user else None,
            'pending_approvals_count': pending_count,
            'unread_notifications_count': unread_notes,
            'google_maps_configured': bool(GOOGLE_MAPS_API_KEY),
            'spft_home_endpoint': home_endpoint_for_user(user) if user else 'dashboard',
            'spft_goal_nav': spft_goal_nav,
            'spft_nav_switch_target': nav_switch_target,
            'spft_parent_view_mode': parent_view_mode,
            'spft_parent_view_child_name': parent_view_child_name,
            'spft_child_location_guard': spft_child_location_guard,
        }
    except Exception as e:
        print(f"Error in context processor: {e}")
        return {
            'current_user_obj': None,
            'greeting_name': None,
            'avatar_initials': None,
            'pending_approvals_count': 0,
            'unread_notifications_count': 0,
            'google_maps_configured': False,
            'spft_home_endpoint': 'dashboard',
            'spft_goal_nav': None,
            'spft_nav_switch_target': None,
            'spft_parent_view_mode': False,
            'spft_parent_view_child_name': None,
            'spft_child_location_guard': False,
        }

if __name__ == '__main__':
    import webbrowser

    # PORT / HOST: override if 5000 is busy (e.g. set PORT=5001 in .env or shell)
    _run_port = int(os.environ.get('PORT', '5000'))
    _run_host = os.environ.get('HOST', '0.0.0.0')
    _use_reloader = os.environ.get('SPFT_NO_RELOADER', '').lower() not in ('1', 'true', 'yes')
    _skip_browser = os.environ.get('SPFT_NO_BROWSER', '').lower() in ('1', 'true', 'yes')

    def _open_browser_once():
        try:
            webbrowser.open(f'http://127.0.0.1:{_run_port}/')
        except Exception:
            pass

    if not _skip_browser:
        _wm = os.environ.get('WERKZEUG_RUN_MAIN')
        if _use_reloader and _wm == 'true':
            threading.Timer(1.0, _open_browser_once).start()
        elif not _use_reloader:
            threading.Timer(0.8, _open_browser_once).start()

    print(
        f'\n[FinWise_AI] Serving at http://127.0.0.1:{_run_port}/ '
        f'(also http://localhost:{_run_port}/)\n'
        f'      If the page does not load: ensure this window stays open, '
        f'or set PORT=5001 if the port is in use.\n'
    )

    try:
        socketio.run(
            app,
            debug=True,
            host=_run_host,
            port=_run_port,
            allow_unsafe_werkzeug=True,
            use_reloader=_use_reloader,
        )
    except OSError as e:
        print(
            f'\n[FinWise_AI] Could not listen on {_run_host}:{_run_port} — {e}\n'
            '      Fix: close the app using that port, or set PORT to another value '
            '(e.g. in .env: PORT=5001).\n'
        )
        raise
