import pytest

from prooflens import app


@pytest.fixture(autouse=True)
def no_real_lean_ahead(monkeypatch):
    """A window has Lean load Mathlib in the background: not the one on this computer, in a test."""
    monkeypatch.setattr(app, "load_ahead", lambda ahead, header: False)
