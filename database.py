"""
Central SQLAlchemy engine and scoped_session factory.

Imported by app (after .env bootstrap) and by db_utils. Do not import app from here.
"""
import os
import tempfile

from sqlalchemy import create_engine
from sqlalchemy.orm import scoped_session, sessionmaker
from sqlalchemy.pool import NullPool, QueuePool

from config import Config
from db_migrations import run_schema_migrations
from models import Base


def _build_engine():
    url = Config.DATABASE_URL

    if os.environ.get("VERCEL") and str(url).startswith("sqlite"):
        url = "sqlite:///" + os.path.join(tempfile.gettempdir(), "finwise.db")

    is_sqlite = str(url).startswith("sqlite")
    kw = {
        "echo": getattr(Config, "SQLALCHEMY_ECHO", False),
        "pool_pre_ping": True,
    }
    if is_sqlite:
        # Default QueuePool (size 5 + overflow) exhausts under threaded Flask + scoped_session.
        # NullPool opens a fresh connection per checkout and closes on return — no QueuePool timeout.
        kw["connect_args"] = {"check_same_thread": False, "timeout": 30}
        kw["poolclass"] = NullPool
    else:
        kw["poolclass"] = QueuePool
        kw["pool_timeout"] = int(os.environ.get("SQLALCHEMY_POOL_TIMEOUT", "60"))
        kw["pool_size"] = int(os.environ.get("SQLALCHEMY_POOL_SIZE", "30"))
        kw["max_overflow"] = int(os.environ.get("SQLALCHEMY_MAX_OVERFLOW", "60"))
    return create_engine(url, **kw)


engine = _build_engine()
Base.metadata.create_all(engine)
run_schema_migrations(engine)
db_session = scoped_session(sessionmaker(bind=engine, expire_on_commit=False))
