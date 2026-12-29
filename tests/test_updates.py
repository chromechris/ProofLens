"""Newer versions: what is believed of what GitHub says, that only the very file it names is ever
run, and that nothing is fetched or installed unasked. GitHub is a stand-in throughout."""
import hashlib
import io
import json
import threading
import time
import urllib.error
from pathlib import Path

import pytest

from prooflens import __version__, app as app_module, updates
from prooflens.app import Controller
from prooflens.stopping import Stopped
from prooflens.updates import Release, UpdateError, Updater, newer, number, read_release
from test_app import call, controller, server  # noqa: F401  (the local server, asked as the page asks it)

REAL = updates.urllib.request.urlopen
PROGRAM = b"MZ the setup program" * 50_000


def said(tag="v99.0.0", program=PROGRAM, **changes):
    """GitHub's answer about a release."""
    asset = {"name": updates.SETUP, "size": len(program), "digest": "sha256:" + hashlib.sha256(program).hexdigest(),
             "state": "uploaded", "browser_download_url": f"{updates.PAGES}/download/{tag}/{updates.SETUP}"}
    asset.update({k: changes.pop(k) for k in list(changes) if k in asset})
    return {"tag_name": tag, "html_url": f"{updates.PAGES}/tag/{tag}", "draft": False, "prerelease": False,
            "assets": [{"name": "ProofLens-win64.zip"}, asset], **changes}


class Reply(io.BytesIO):
    def __init__(self, data, url):
        super().__init__(data)
        self.url = url

    def geturl(self):
        return self.url


class GitHub:
    def __init__(self):
        self.answer, self.program, self.asked, self.lands = said(), PROGRAM, [], "https://objects.example/x"

    def __call__(self, request, *args, timeout=None):
        if not getattr(request, "full_url", request).startswith("https://"):
            return REAL(request, *args)  # the app's own server
        self.asked.append(request)
        if request.full_url == updates.LATEST:
            if isinstance(self.answer, Exception):
                raise self.answer
            return Reply(json.dumps(self.answer).encode(), updates.LATEST)
        return Reply(self.program, self.lands)


@pytest.fixture
def github(monkeypatch):
    there = GitHub()
    monkeypatch.setattr(updates.urllib.request, "urlopen", there)
    return there


def test_versions_are_compared_as_numbers():
    assert newer("1.10.0", "1.9.9") and newer("v2.0", "1.99") and newer("1.6.0.1", "1.6")
    assert not newer("1.6", "1.6.0") and not newer("v1.6.0", "1.6.0") and not newer("1.5.9", "1.6.0")
    for odd in ("", "latest", "1", "1.6.0-beta", "1.6.x", "v1.6.0; rm", "1..6"):
        assert number(odd) is None and not newer(odd, "0.1")


def test_a_release_is_read_and_nothing_odd_is_believed():
    good = read_release(said())
    assert good == Release("99.0.0", f"{updates.PAGES}/tag/v99.0.0", f"{updates.PAGES}/download/v99.0.0/{updates.SETUP}",
                           len(PROGRAM), hashlib.sha256(PROGRAM).hexdigest())
    for nothing in (None, [], {}, said(draft=True), said(prerelease=True), said(tag="nightly"), said(tag_name=7)):
        assert read_release(nothing) is None
    # A release that can be named, but whose setup program is not to be run
    for odd in ({"browser_download_url": "https://example.com/ProofLens-Setup.exe"},
                {"browser_download_url": f"{updates.PAGES}/download/v98.0.0/{updates.SETUP}"},
                {"browser_download_url": f"http://github.com/{updates.REPOSITORY}/releases/download/v99.0.0/{updates.SETUP}"},
                {"digest": None}, {"digest": "md5:123"}, {"size": 0}, {"size": True}, {"size": updates.MOST + 1},
                {"state": "starter"}, {"name": "Other.exe"}, {"assets": None}):
        found = read_release(said(**odd))
        assert found.version == "99.0.0" and not found.url and not found.sha256, odd
    assert read_release(said(html_url="https://example.com/")).page == updates.PAGES


def test_looking_says_nothing_about_the_user(github):
    assert updates.latest().version == "99.0.0"
    (request,) = github.asked
    assert request.full_url == updates.LATEST and request.data is None
    assert {k.lower(): v for k, v in request.header_items()} == {"user-agent": "ProofLens", "accept": "application/vnd.github+json"}


def test_what_goes_wrong_while_looking_is_said(github):
    github.answer = urllib.error.HTTPError(updates.LATEST, 404, "", {}, None)
    assert updates.latest() is None  # no release yet
    for wrong, words in ((urllib.error.HTTPError(updates.LATEST, 403, "", {}, None), "Try again in an hour"),
                         (urllib.error.HTTPError(updates.LATEST, 500, "", {}, None), "error 500"),
                         (urllib.error.URLError("no route"), "Check the internet connection"), (TimeoutError("slow"), "slow")):
        github.answer = wrong
        with pytest.raises(UpdateError, match=words):
            updates.latest()


def test_only_the_very_file_of_the_release_gets_its_name(github, tmp_path):
    release, seen = read_release(said()), []
    setup = updates.download(release, tmp_path, lambda done, size: seen.append((done, size)))
    assert setup == tmp_path / updates.SETUP and setup.read_bytes() == PROGRAM and seen[-1] == (len(PROGRAM), len(PROGRAM))
    setup.unlink()
    for wrong in (PROGRAM[:-1] + b"!", PROGRAM[:-1], PROGRAM + b"!", b""):
        github.program = wrong
        with pytest.raises(UpdateError, match="not the file GitHub has"):
            updates.download(release, tmp_path)
        assert not list(tmp_path.iterdir())
    github.program, github.lands = PROGRAM, "http://objects.example/x"  # sent on to an open connection
    with pytest.raises(UpdateError, match="secure connection"):
        updates.download(release, tmp_path)
    github.lands = "https://objects.example/x"
    with pytest.raises(Stopped):
        updates.download(release, tmp_path, should_stop=lambda: True)
    with pytest.raises(UpdateError, match="no setup program"):
        updates.download(Release("99.0.0", updates.PAGES), tmp_path)
    assert not (tmp_path / updates.SETUP).exists()


@pytest.fixture
def packaged(github, monkeypatch, tmp_path):
    """The packaged app, whose setup program is noted instead of started."""
    here, left, started = tmp_path / "It's here", [], []
    monkeypatch.setattr(updates, "program_folder", lambda: here)
    monkeypatch.setattr(updates, "begin", lambda setup, folder: started.append((setup, folder, setup.read_bytes())))
    u = Updater(tmp_path / "updates", lambda: left.append(True))
    u.left, u.started, u.here = left, started, here
    return u


def test_a_newer_version_is_told_of_and_installed_only_when_asked(packaged, github):
    packaged.check(asked=False).join()
    now = packaged.status()
    assert (now["state"], now["version"], now["installs"], now["size"]) == ("available", "99.0.0", True, len(PROGRAM))
    assert len(github.asked) == 1 and not packaged.started and not packaged.left and not packaged.folder.exists()
    packaged.install().join()
    ((setup, folder, data),) = packaged.started
    assert data == PROGRAM and folder == packaged.here and packaged.folder in setup.parents
    assert packaged.left == [True] and packaged.status()["state"] == "starting"
    with pytest.raises(ValueError):  # it is under way
        packaged.install()


def test_the_same_or_an_older_version_is_no_update(packaged, github):
    for tag in ("v" + __version__, "v0.9"):
        github.answer = said(tag=tag)
        packaged.check().join()
        assert packaged.status()["state"] == "none" and packaged.status()["version"] == ""
        with pytest.raises(ValueError, match="no newer version"):
            packaged.install()


def test_being_offline_is_mentioned_only_to_who_asked(packaged, github):
    github.answer = urllib.error.URLError("no route")
    packaged.check(asked=False).join()
    assert packaged.status()["state"] == "idle" and packaged.status()["message"] == ""
    packaged.check().join()
    assert packaged.status()["state"] == "error" and "no route" in packaged.status()["message"]


def test_a_damaged_download_is_not_run_and_can_be_tried_again(packaged, github):
    packaged.check().join()
    github.program = PROGRAM[:-1] + b"!"
    packaged.install().join()
    now = packaged.status()
    assert now["state"] == "error" and "thrown away" in now["message"] and now["version"] == "99.0.0"
    assert not packaged.started and not packaged.left
    github.program = PROGRAM
    packaged.install().join()
    assert len(packaged.started) == 1 and packaged.left == [True]


def test_a_cancelled_download_changes_nothing(packaged, github, monkeypatch):
    packaged.check().join()
    under_way, real = threading.Event(), updates.download

    def slowly(release, folder, report, should_stop):
        under_way.set()
        while not should_stop():
            time.sleep(0.01)
        return real(release, folder, report, should_stop)

    monkeypatch.setattr(updates, "download", slowly)
    thread = packaged.install()
    assert under_way.wait(5) and packaged.status()["state"] == "downloading"
    assert packaged.check() is None  # not looked for meanwhile
    packaged.stop()
    thread.join(5)
    assert packaged.status()["state"] == "available" and not packaged.started and not packaged.left


def test_a_copy_that_cannot_replace_itself_points_to_the_page(packaged, github, monkeypatch):
    monkeypatch.setattr(updates, "program_folder", lambda: None)
    opened = []
    monkeypatch.setattr(updates.webbrowser, "open", opened.append)
    packaged.check().join()
    assert packaged.status()["state"] == "available" and not packaged.status()["installs"]
    with pytest.raises(ValueError, match="from its page"):
        packaged.install()
    packaged.show()
    assert opened == [f"{updates.PAGES}/tag/v99.0.0"]


def test_as_the_app_opens_old_setup_programs_go_and_the_setting_is_heeded(packaged, github):
    old = packaged.folder / "abc" / updates.SETUP
    old.parent.mkdir(parents=True)
    old.write_bytes(PROGRAM)
    packaged.at_start(look=False).join(10)
    assert not old.parent.exists() and not github.asked
    packaged.at_start(look=True)
    end = time.monotonic() + 5
    while packaged.status()["state"] != "available":
        assert time.monotonic() < end
        time.sleep(0.01)


def test_the_setup_program_is_started_on_the_copy_that_runs(monkeypatch, tmp_path):
    started = []
    monkeypatch.setattr(updates.subprocess, "Popen", lambda command, **options: started.append((command, options)))
    for registered, more in ((True, []), (False, ["--no-register"])):
        monkeypatch.setattr(updates, "is_registered", lambda folder: registered)
        updates.begin(tmp_path / "x" / updates.SETUP, tmp_path / "It's here")
        command, options = started.pop()
        assert command == [str(tmp_path / "x" / updates.SETUP), "--update", "--dir", str(tmp_path / "It's here"), *more]
        # Started in the app's folder it would keep that folder from being replaced.
        assert options["cwd"] == str(tmp_path / "x") and options["env"]["PYINSTALLER_RESET_ENVIRONMENT"] == "1"


def test_the_window_asks_for_updates_and_switches_looking_off(server, github):  # noqa: F811
    base, token = server
    url = base + "/"
    status = lambda: call(url + "api/status", token)[1]  # noqa: E731
    assert status()["settings"]["updates"] is True and status()["update"]["state"] == "idle"
    assert call(url + "api/update", token, {"what": "check"})[0] == 200
    end = time.monotonic() + 5
    while status()["update"]["state"] != "available":
        assert time.monotonic() < end
        time.sleep(0.02)
    assert status()["update"]["version"] == "99.0.0"
    assert call(url + "api/update", token, {"what": "install"})[0] == 400  # run from source
    assert call(url + "api/update", token, {"what": "format"})[0] == 400
    assert call(url + "api/update", None, {"what": "check"})[0] == 403
    assert call(url + "api/settings", token, {"updates": False})[0] == 200
    assert status()["settings"]["updates"] is False


def test_the_setting_lasts_and_leaving_closes_the_window(tmp_path):
    c = Controller(tmp_path)
    c.update_settings({"updates": False})
    c.update_settings({"updates": "yes"})  # not an answer
    again = Controller(tmp_path)
    assert again.settings.data["updates"] is False
    closed = []
    again.window = type("Window", (), {"destroy": lambda self: closed.append(True)})()
    again.updates.leave()
    assert closed == [True] and again.leaving.is_set()


def test_run_from_source_nothing_is_looked_for(monkeypatch, github, tmp_path):
    assert updates.program_folder() is None
    monkeypatch.setattr(app_module, "app_data_dir", lambda: tmp_path)
    monkeypatch.setattr(threading.Event, "wait", lambda self, timeout=None: True)
    monkeypatch.setattr(app_module, "let_go_of_models", lambda: None)
    assert app_module.main(["--no-window"]) == 0 and not github.asked


def test_the_app_and_the_setup_program_agree():
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "packaging"))
    import setup_app
    assert updates.UNINSTALL_KEY == setup_app.UNINSTALL_KEY
