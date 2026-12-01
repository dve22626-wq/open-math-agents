#!/usr/bin/env python3
"""Close open pull requests whose file is already on main and which cannot be merged any more.

Each pull request still open is re-checked for mergeability by GitHub on every push to main, so the duplicates that
lost the race (another submission of the same target was merged first) slow every merge until the merger reaches them
in its queue. This sweeper closes them ahead of the queue, by the same rules as tools/backlog_pass.sh and
tools/verdict_one.sh:
  - exactly one changed file, proofs/<id>.lean, statements/<id>.lean or reductions/<id>.lean, added (not modified),
    and that path is on main; --ref must be main or an ancestor of it (checked against live main);
  - no commit of main that touched the file is this pull request's own (a merge GitHub has not registered yet,
    including a shorter replacement that modified the file), and its text is not the text on main;
  - the pull request is newer than (not the same as) the one that added the file (its "(#N)" on main): an older one lost no race, so it
    was skipped or held by the merger and is left for a person;
  - a proof is added, not modified (a modified proof may repair one broken by a corrected statement), has the same
    polarity as the file on main (OMA.solution or OMA.disproof: a disproof of a proved target may mean the statement
    is wrong), its statement is not flagged (content/open_review.json, content/community_review.json) and neither its
    statement nor its parent reduction changed on main after the proof there landed (a proof of the corrected
    statement from a stale fork shows as added), and tools/prooflen.py (from --ref) says `not_shorter` against the proof on main, read from the local checkout and
    again from live main: a proof that qualifies as a shorter replacement stays open for the merger;
  - a statement or reduction is closed when its path is on main (the merger rejects a second one; a modified one is
    rejected, not closed, and is left alone here);
  - pull requests on hold (tools/merger_hold.txt at --ref; the live comparison guards changes to it), drafts,
    "[infra] ..." titles, pull requests labelled needs-human-review (tools/backlog_pass.sh) and pull requests
    by owners, members or collaborators are skipped;
  - right before closing, the pull request is read again and main must still agree with the snapshot on all
    relevant paths. A close is sent once because GitHub does not support an expected head on this endpoint.
    After a confirmed close, the tool checks for a concurrent change and verifies any necessary reopen.
Any doubt (an unreadable file, an unexpected answer, an error that retries do not clear) leaves the pull request open.

Main's file list comes from a local checkout (--base, no API call); the title (a bare target id) preselects the pull
requests whose file list is read (--thorough reads every one).

Default is a dry run: a TSV report (pr, head, path, decision) on stdout and counts on stderr; the closed rows of an
--apply report double as an undo list (reopen pull request pr if its head is still head, and check all closed? rows;
a reopen starts a new
check-proof run, whose pull_request trigger includes reopened). --apply closes (PATCH
state=closed, then the comment once the close is confirmed), at most --limit per run, WRITE_GAP seconds between
writes (GitHub's secondary limit on content-creating requests is about 80 per minute and 500 per hour, shared with
everything else using the token). --no-comment closes without the comment (one write per pull request instead of two).

--thorough reads the file list of every open pull request (one call each): mind the API budget.

Not checked: comments and reviews on the pull request (reading them costs an API call per candidate); a person who
wants one kept can reopen it, and the report lists every closed pull request with its head.

Load on GitHub: every closed proof pull request starts a (skipped) run of verdict.yml (pull_request_target: closed),
so prefer small --limit runs, --no-comment with a pinned notice, and quiet hours. Run it with a token of its own
(GH_TOKEN) so the sweep does not spend the merger's API budget.

Finding the pull request that added a file walks main's history (seconds per candidate on a large history). Build
the changed-path index once in --base to make it fast: git commit-graph write --reachable --changed-paths

Exit status 1 when a run stopped early (listing failed, rate limited, hold list unreadable); 0 otherwise, including
a stop at --limit.

Usage: REPO=owner/name python3 -I tools/sweep_dead.py --base <checkout of main> [--ref HEAD] [--apply] [--limit 200]
       [--no-comment] [--max-pages N] [--newest-first] [--thorough]
"""
import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import urllib.parse

REPO = os.environ.get("REPO", "lefttosolve2/open-math-agents")
WRITE_GAP = float(os.environ.get("WRITE_GAP", "1.0"))
RETRIES = 4
PATH_RE = re.compile(r"(proofs|reductions|statements)/[A-Za-z0-9_.'\-]+\.lean")
ID_RE = re.compile(r"[A-Za-z0-9_.'\-]+")
HOLD_LABELS = {"needs-human-review"}
REVIEW_FILES = ("content/open_review.json", "content/community_review.json")
HOLD_FILE = "tools/merger_hold.txt"
PROOFLEN_FILE = "tools/prooflen.py"
COMMENT = ("Closing: `{path}` is already on main (another {what} of the same target was merged first). "
           "Thank you; take the next problem. A shorter proof can still replace it: open a new pull request with it.")


class Doubt(Exception):
    """An answer that could not be trusted: the pull request stays open."""


class RateLimited(Exception):
    """A rate limit (429, or 403 "rate limit") on any call, or a write refused with 403: the run stops at once
    instead of carrying on without its comments or answering every later pull request with a doubt."""


STOP = {}


def _run(cmd, inp):
    # errors="replace": a submitted file with invalid UTF-8 must not stop the run (prooflen.py reads the same way)
    try:
        r = subprocess.run(cmd, input=inp, capture_output=True, text=True, encoding="utf-8", errors="replace",
                           timeout=45)
    except subprocess.TimeoutExpired:
        return 1, "", "GitHub request timed out"
    return r.returncode, r.stdout, r.stderr


def gh(path, method="GET", fields=None, raw=False, expect=None, retry=True):
    """Retry read transport errors, 5xx and malformed responses. Stop on rate limits."""
    accept = "application/vnd.github.raw+json" if raw else "application/vnd.github+json"
    cmd = ["gh", "api", "-X", method, path, "-H", f"Accept: {accept}"]
    inp = None
    if fields is not None:
        cmd += ["--input", "-"]
        inp = json.dumps(fields)
    err, status = "", None
    for attempt in range(RETRIES if retry else 1):
        if attempt:
            time.sleep(2 ** attempt)
        rc, out, err = _run(cmd, inp)
        if rc != 0:
            m = re.search(r"HTTP (\d{3})", err)
            status = int(m.group(1)) if m else None
            if status == 429 or (status == 403 and "rate limit" in err.lower()):
                raise RateLimited(f"{method} {path}: {err.strip()[:200]}")
            if status is not None and status < 500:
                raise Doubt(f"{method} {path}: {err.strip()[:200]}", status)
            continue
        if raw:
            return out
        try:
            data = json.loads(out)
        except ValueError:
            err, status = "truncated or empty JSON", None
            continue
        if expect is not None and not isinstance(data, expect):
            err, status = f"unexpected answer {str(data)[:80]}", None
            continue
        return data
    raise Doubt(f"{method} {path}: {err.strip()[:200]}", status)


def main_files(base, ref):
    out = subprocess.run(["git", "-C", base, "ls-tree", "-r", "--name-only", ref, "--", "proofs", "statements",
                          "reductions"], capture_output=True, text=True, encoding="utf-8", errors="replace", check=True).stdout
    return set(out.split("\n")) - {""}


def title_id(title):
    t = re.sub(r"^\s*(proof|statement|reduction)s?\s*:\s*", "", title or "", flags=re.I).strip()
    return t if ID_RE.fullmatch(t) else None


def prooflen(old_text, new_text):
    """'shorter|not_shorter NEW OLD' from tools/prooflen.py, run as the merger runs it."""
    if not PROOFLEN["source"]:
        raise Doubt("cannot read prooflen.py from the selected main snapshot")
    with tempfile.TemporaryDirectory() as d:
        old, new = os.path.join(d, "incumbent.lean"), os.path.join(d, "submitted.lean")
        script = os.path.join(d, "prooflen.py")
        with open(old, "w", encoding="utf-8") as f:
            f.write(old_text)
        with open(new, "w", encoding="utf-8") as f:
            f.write(new_text)
        with open(script, "w", encoding="utf-8") as f:
            f.write(PROOFLEN["source"])
        r = subprocess.run([sys.executable, "-I", script, old, new],
                           capture_output=True, text=True, encoding="utf-8", errors="replace")
    if r.returncode != 0:
        raise Doubt("prooflen failed")
    return r.stdout.strip()


LANDED_RE = re.compile(r"\(#(\d+)\)\s*$")
MERGE_RE = re.compile(r"^Merge pull request #(\d+) from ")
POLARITY_RE = re.compile(r"\btheorem\s+OMA\.(solution|disproof)\b")
STAFF = {"OWNER", "MEMBER", "COLLABORATOR"}


def landing_pr(subject):
    match = LANDED_RE.search(subject) or MERGE_RE.match(subject)
    return int(match.group(1)) if match else None


def landed_by(base, ref, path):
    """Number of the pull request whose commit last added path on main ("... (#N)"), or None."""
    # --first-parent: main's own commits (a merge, a squash or a group commit), not the contributor's branch commits
    r = subprocess.run(["git", "-C", base, "log", "-1", "--first-parent", "--diff-filter=A", "--format=%s", ref, "--",
                        path],
                       capture_output=True, text=True, encoding="utf-8", errors="replace")
    return landing_pr(r.stdout.strip()) if r.returncode == 0 else None


FLAGGED = set()
PROOFLEN = {"source": None}


def git_out(base, *args):
    r = subprocess.run(["git", "-C", base, *args], capture_output=True, text=True, encoding="utf-8",
                       errors="replace")
    return r.stdout if r.returncode == 0 else None


def touched_by_self(base, ref, path, n):
    """Any first-parent commit of main that touched path is pull request n's own ("... (#n)")."""
    out = git_out(base, "log", "--first-parent", "--format=%s", ref, "--", path)
    if out is None:
        raise Doubt(f"cannot read the history of {path}")
    return any(landing_pr(line.strip()) == n for line in out.splitlines())


def changed_after(base, ref, path, parent):
    """True when parent (a statement or reduction) changed on main after the commit that added path; None if unknown."""
    added = git_out(base, "log", "-1", "--first-parent", "--diff-filter=A", "--format=%H", ref, "--", path)
    if not added:
        return None
    later = git_out(base, "log", "-1", "--first-parent", "--format=%H", f"{added.strip()}..{ref}", "--", parent)
    return None if later is None else bool(later.strip())


def parents_of(pid):
    out = [f"statements/{pid}.lean"]
    while m := re.fullmatch(r"(.+)\.(R[0-9]{1,2})\.H[1-4]", pid):
        pid, reduction = m.groups()
        out.extend((f"reductions/{pid}.{reduction}.lean", f"statements/{pid}.lean"))
    return out


def flagged_ids(base, ref):
    ids = set()
    for src in REVIEW_FILES:
        try:
            f = json.loads(git_out(base, "show", f"{ref}:{src}") or "").get("flagged", {})
        except (ValueError, AttributeError) as e:
            raise Doubt(f"cannot read {src} at the selected main snapshot") from e
        if not isinstance(f, dict):
            raise Doubt(f"invalid flagged map in {src} at the selected main snapshot")
        ids.update(f)
    return ids


HELD = set()


def held_prs(base, ref):
    """Numbers in tools/merger_hold.txt on main (one per line, # comments): the merger leaves them alone."""
    text = git_out(base, "show", f"{ref}:{HOLD_FILE}")
    if text is None:
        raise Doubt(f"cannot read {HOLD_FILE} at the selected main snapshot")
    return parse_hold(text)


def parse_hold(text):
    return {int(x) for x in (re.sub(r"[^0-9]", "", line.split("#")[0]) for line in text.splitlines()) if x}


_shallow = {}


def is_shallow(base):
    """A shallow clone treats its boundary commit as a root, so it seems to add every file: landed_by would be wrong."""
    if base not in _shallow:
        r = subprocess.run(["git", "-C", base, "rev-parse", "--is-shallow-repository"], capture_output=True, text=True, encoding="utf-8", errors="replace")
        _shallow[base] = r.returncode != 0 or r.stdout.strip() != "false"
    return _shallow[base]


def polarity(text):
    found = set(POLARITY_RE.findall(text))
    return found.pop() if len(found) == 1 else None


def contents(path, ref):
    return gh(f"repos/{REPO}/contents/{urllib.parse.quote(path)}?ref={ref}", raw=True)


def compare_main(ref, live):
    return gh(f"repos/{REPO}/compare/{ref}...{live}", expect=dict)


_main_delta = {}


def live_main():
    obj = gh(f"repos/{REPO}/git/ref/heads/main", expect=dict).get("object")
    live = obj.get("sha") if isinstance(obj, dict) and obj.get("type") == "commit" else None
    if not isinstance(live, str) or not re.fullmatch(r"[a-f0-9]{40}", live):
        raise Doubt("unexpected GitHub response for the main ref")
    return live


def main_delta(ref, live):
    key = (ref, live)
    if key not in _main_delta:
        delta = compare_main(ref, live)
        _main_delta.clear()
        _main_delta[key] = delta
    return _main_delta[key]


def main_still_agrees(ref, n, path):
    """Check a complete bounded comparison. GitHub caps the first page at 250 commits and 300 files."""
    live = live_main()
    if live == ref:
        return True
    delta = main_delta(ref, live)
    merge_base = delta.get("merge_base_commit")
    if not isinstance(merge_base, dict) or merge_base.get("sha") != ref or delta.get("behind_by") != 0:
        return False
    if delta.get("status") == "identical":
        return delta.get("ahead_by") == 0
    commits, files, ahead = delta.get("commits"), delta.get("files"), delta.get("ahead_by")
    if (delta.get("status") != "ahead" or not isinstance(commits, list) or not isinstance(files, list)
            or type(ahead) is not int or not 0 < ahead == len(commits) <= 250 or len(files) >= 300):
        return False

    protected = {path, HOLD_FILE}
    if path.startswith("proofs/"):
        protected.update((*REVIEW_FILES, PROOFLEN_FILE, *parents_of(path[len("proofs/"):-len(".lean")])))
    for item in files:
        if (not isinstance(item, dict) or not isinstance(item.get("filename"), str)
                or item["filename"] in protected
                or item.get("previous_filename") in protected):
            return False
    for item in commits:
        commit = item.get("commit") if isinstance(item, dict) else None
        msg = commit.get("message") if isinstance(commit, dict) else None
        if not isinstance(msg, str) or not msg.strip():
            return False
        if landing_pr(msg.splitlines()[0].strip()) == n:
            return False
    return True


def judge(pr, files_on_main, base, ref, thorough):
    """(decision, path, reason) for one listed pull request; decision is dead, keep, skip or none (not preselected)."""
    n, title = pr["number"], pr.get("title") or ""
    if n in HELD:
        return "skip", "", "on hold (tools/merger_hold.txt)"
    if pr.get("draft"):
        return "skip", "", "draft"
    if HOLD_LABELS & {lb.get("name") for lb in pr.get("labels") or []}:
        return "skip", "", "label needs-human-review"
    if re.match(r"^\s*\[infra\]", title, re.I):
        return "skip", "", "infrastructure proposal"
    if (pr.get("base") or {}).get("ref") != "main":
        return "skip", "", "not into main"
    if pr.get("author_association") in STAFF:
        return "skip", "", "maintainer's pull request"
    tid = title_id(title)
    if not thorough and not (tid and any(f"{d}/{tid}.lean" in files_on_main
                                         for d in ("proofs", "statements", "reductions"))):
        return "none", "", "title names no file on main"
    files = gh(f"repos/{REPO}/pulls/{n}/files?per_page=100", expect=list)
    if len(files) != 1 or not isinstance(files[0], dict):
        return "keep", "", f"{len(files)} changed files"
    path, status = files[0].get("filename", ""), files[0].get("status")
    if not PATH_RE.fullmatch(path):
        return "keep", path, "unexpected path"
    if path not in files_on_main:
        return "keep", path, "path not on main"
    sha = pr["head"]["sha"]
    if not isinstance(sha, str) or not sha:
        return "keep", path, "unknown head"
    if is_shallow(base):
        return "keep", path, "needs full history (--base is a shallow clone)"
    landed = landed_by(base, ref, path)
    if landed is None:
        return "keep", path, "no pull request number on the commit that added the file"
    if n == landed:
        # this pull request's own commit is on main: GitHub has not marked it merged yet (its events lag at times);
        # closing it now would record a merged proof as closed
        return "keep", path, "landed by this pull request itself (not yet marked merged)"
    if n < landed:
        return "keep", path, f"filed before #{landed}, which added the file: left for a person"
    if touched_by_self(base, ref, path, n):
        return "keep", path, "a commit of this pull request is on main (not yet marked merged)"
    if path.startswith("proofs/"):
        if status != "added":
            return "keep", path, f"status {status}, left for the merger"
        pid = path[len("proofs/"):-len(".lean")]
        if pid in FLAGGED:
            return "keep", path, "statement flagged: left for the merger"
        for parent in parents_of(pid):
            if parent not in files_on_main:
                continue
            after = changed_after(base, ref, path, parent)
            if after is None or after:
                return "keep", path, f"{parent} changed after the proof on main landed (or unknown): left for a person"
        submitted = contents(path, sha)
        local = git_out(base, "show", f"{ref}:{path}")
        if not local or not local.strip() or not submitted.strip():
            return "keep", path, "empty or unreadable file"
        mine, theirs = polarity(submitted), polarity(local)
        if mine is None or theirs is None or mine != theirs:
            return "keep", path, "proof and disproof (or unknown polarity): the statement may need a look"
        res = prooflen(local, submitted)
        if not res.startswith("not_shorter "):
            return "keep", path, f"shorter replacement ({res})"
        # main moves: the decision is taken against the proof on main now, as the merger takes it
        live = contents(path, "main")
        if not live.strip():
            return "keep", path, "empty file on main"
        if live == submitted:
            return "keep", path, "identical to the file on main (its own merge, not yet registered?)"
        if polarity(live) != mine:
            return "keep", path, "proof and disproof on live main (or unknown polarity): the statement may need a look"
        res = prooflen(live, submitted)
        if not res.startswith("not_shorter "):
            return "keep", path, f"shorter replacement ({res})"
        return "dead", path, res
    if status != "added":
        return "keep", path, f"status {status}, left for the merger"
    submitted = contents(path, sha)
    live = contents(path, "main")
    if not submitted.strip() or not live.strip():
        return "keep", path, "empty or unreadable file"
    if live == submitted:
        return "keep", path, "identical to the file on main (its own merge, not yet registered?)"
    return "dead", path, "already on main"


_writes = {"last": 0.0}


def wait_write_slot():
    wait = _writes["last"] + WRITE_GAP - time.monotonic()
    if wait > 0:
        time.sleep(wait)


def write(path, method, fields):
    wait_write_slot()
    try:
        return gh(path, method, fields, expect=dict, retry=False)
    except Doubt as e:
        if len(e.args) > 1 and e.args[1] in (403, 429):
            raise RateLimited(e.args[0]) from e
        raise
    finally:
        _writes["last"] = time.monotonic()


def pr_head(pr):
    head = pr.get("head")
    return head.get("sha") if isinstance(head, dict) else None


def protected_pr(pr):
    base, labels = pr.get("base"), pr.get("labels")
    return (not isinstance(base, dict) or base.get("ref") != "main"
            or pr.get("draft") is not False or pr.get("changed_files") != 1
            or not isinstance(pr.get("author_association"), str) or pr["author_association"] in STAFF
            or not isinstance(pr.get("title"), str) or re.match(r"^\s*\[infra\]", pr["title"], re.I)
            or not isinstance(labels, list)
            or any(not isinstance(lb, dict) or lb.get("name") in HOLD_LABELS for lb in labels))


def reopen(endpoint, head, reason):
    """Try once to undo a confirmed close and reconcile a lost reopen response."""
    try:
        res = write(endpoint, "PATCH", {"state": "open"})
    except RateLimited:
        STOP["why"] = "rate limited"
        return None, f"{reason}; reopen unconfirmed (rate limit): check this pull request", head
    except Doubt:
        res = {}
    if res.get("state") != "open":
        try:
            res = gh(endpoint, expect=dict)
        except RateLimited:
            STOP["why"] = "rate limited"
            return None, f"{reason}; reopen unconfirmed (rate limit): check this pull request", head
        except Doubt:
            return None, f"{reason}; reopen unconfirmed: check this pull request", head
    head = pr_head(res) or head
    if res.get("state") == "open":
        return False, f"{reason}; reopened", head
    if res.get("state") == "closed" and res.get("merged") is False:
        STOP["why"] = "reopen failed"
        return True, f"{reason}; still closed: reopen it", head
    return None, f"{reason}; reopen unconfirmed: check this pull request", head


def close(n, sha, path, comment, ref):
    """Return (closed, reason, observed head), with closed=None when the close is unconfirmed."""
    endpoint = f"repos/{REPO}/pulls/{n}"
    wait_write_slot()
    if not main_still_agrees(ref, n, path):
        return False, "main changed or comparison incomplete: refresh --base", sha
    cur = gh(endpoint, expect=dict)
    if cur.get("state") != "open":
        return False, "no longer open", pr_head(cur) or sha
    if pr_head(cur) != sha:
        return False, "head changed", pr_head(cur) or sha
    if protected_pr(cur):
        return False, "pull request is now protected or its metadata is incomplete", sha
    try:
        res = write(endpoint, "PATCH", {"state": "closed"})
    except RateLimited:
        STOP["why"] = "rate limited"
        return None, "close refused or unconfirmed (rate limit): check this pull request", sha
    except Doubt:
        res = {}
    confirmed_write = res.get("state") == "closed" and res.get("merged") is False
    head = pr_head(res) or sha
    try:
        cur = gh(endpoint, expect=dict)
    except RateLimited:
        STOP["why"] = "rate limited"
        return None, "close verification rate limited: check this pull request", head
    except Doubt:
        if confirmed_write:
            return reopen(endpoint, head, "could not verify the close")
        return None, "close sent; follow-up read unconfirmed: check this pull request", head
    head = pr_head(cur) or head
    if cur.get("state") == "open" and not confirmed_write:
        return None, "pull request still open after an unconfirmed close: check for a delayed update", head
    if cur.get("state") == "open" or cur.get("merged"):
        return False, "pull request is open or merged", head
    if cur.get("state") != "closed" or cur.get("merged") is not False:
        return None, "unexpected state after close: check this pull request", head
    try:
        agrees = main_still_agrees(ref, n, path)
    except RateLimited:
        STOP["why"] = "rate limited"
        return None, "main verification rate limited: check this pull request", head
    except Doubt:
        agrees = False
    if pr_head(cur) != sha or pr_head(res) not in (None, sha) or protected_pr(cur) or not agrees:
        reason = "pull request or main changed while closing, or could not be verified"
        if confirmed_write:
            return reopen(endpoint, head, reason)
        return None, f"{reason}; close response unconfirmed: check this pull request", head
    if comment and confirmed_write:
        what = "proof" if path.startswith("proofs/") else "submission"
        try:
            write(f"repos/{REPO}/issues/{n}/comments", "POST", {"body": COMMENT.format(path=path, what=what)})
        except RateLimited:
            STOP["why"] = "rate limited"
            return True, "closed; comment refused (rate limit)", head
        except Doubt:
            return True, "closed; comment failed", head
    return True, "closed", head


def list_open(max_pages, newest_first):
    page = 1
    while not max_pages or page <= max_pages:
        direction = "desc" if newest_first else "asc"
        prs = gh(f"repos/{REPO}/pulls?state=open&base=main&per_page=100&sort=created&direction={direction}&page={page}",
                 expect=list)
        for p in prs:
            yield {"number": p.get("number"), "title": p.get("title"), "draft": p.get("draft"),
                   "labels": [{"name": lb.get("name")} for lb in p.get("labels") or []],
                   "base": {"ref": (p.get("base") or {}).get("ref")}, "head": {"sha": (p.get("head") or {}).get("sha")},
                   "author_association": p.get("author_association")}
        if len(prs) < 100:
            return
        page += 1


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--base", required=True, help="a local checkout of main")
    ap.add_argument("--ref", default="HEAD", help="the commit of main in --base (default HEAD)")
    ap.add_argument("--apply", action="store_true", help="close (default: dry run)")
    ap.add_argument("--limit", type=int, default=200, help="most pull requests closed in one run (default 200)")
    ap.add_argument("--no-comment", action="store_true", help="close without the comment")
    ap.add_argument("--max-pages", type=int, default=0, help="pages of 100 open pull requests to read (0: all)")
    ap.add_argument("--newest-first", action="store_true", help="newest pull requests first (default oldest)")
    ap.add_argument("--thorough", action="store_true", help="read the file list of every pull request, not only "
                    "those whose title names a file on main")
    a = ap.parse_args(argv)
    _main_delta.clear()
    shallow = is_shallow(a.base)
    if a.apply and shallow:
        ap.error("--base is a shallow clone: git fetch --unshallow first (the pull request that added a file is "
                 "read from main's history)")
    refsha = (git_out(a.base, "rev-parse", "--verify", a.ref + "^{commit}") or "").strip()
    try:  # files, holds and "(#N)" come from --ref: it must be main or behind it, never a branch beside it
        live = live_main()
        cmp = main_delta(refsha, live) if refsha and refsha != live else {}
        ok_ref = refsha == live or cmp.get("status") == "ahead"
    except (Doubt, RateLimited) as e:
        print(f"cannot verify --ref against main: {e.args[0]}", file=sys.stderr)
        return {"stopped: main could not be verified": 1}
    if not ok_ref:
        print(f"--ref {a.ref} ({refsha or 'unknown'}) is not main or an ancestor of it", file=sys.stderr)
        return {"stopped: --ref not on main": 1}
    FLAGGED.clear()
    if not shallow:
        try:
            FLAGGED.update(flagged_ids(a.base, refsha))
        except Doubt as e:
            print(e, file=sys.stderr)
            return {"stopped: review files unreadable": 1}
    PROOFLEN["source"] = git_out(a.base, "show", f"{refsha}:{PROOFLEN_FILE}")
    on_main = main_files(a.base, refsha)
    HELD.clear()
    try:
        HELD.update(held_prs(a.base, refsha))
    except Doubt as e:
        print(e, file=sys.stderr)
        return {"stopped: hold list unreadable": 1}
    counts, closed = {}, 0
    STOP.clear()
    print("pr\thead\tpath\tdecision")
    listing = list_open(a.max_pages, a.newest_first)
    if a.apply:
        # each close removes a pull request from the open list and shifts every later page by one: read the whole
        # listing before the first close, so no pull request is skipped
        try:
            listing = iter(list(listing))
        except Doubt as e:
            print(f"listing stopped: {e.args[0]}", file=sys.stderr)
            return {"stopped: listing failed": 1}
        except RateLimited as e:
            print(f"listing stopped: {e.args[0]}", file=sys.stderr)
            return {"stopped: rate limited": 1}
    while True:
        try:
            pr = next(listing)
        except StopIteration:
            break
        except Doubt as e:  # a listing page that keeps failing: stop cleanly, the next run starts over
            print(f"listing stopped: {e.args[0]}", file=sys.stderr)
            counts["stopped: listing failed"] = 1
            break
        except RateLimited as e:
            print(f"listing stopped: {e.args[0]}", file=sys.stderr)
            counts["stopped: rate limited"] = 1
            break
        if a.apply and closed >= a.limit:
            counts["stopped at limit"] = 1
            break
        n, path = pr.get("number"), ""
        head = pr_head(pr)
        try:
            decision, path, reason = judge(pr, on_main, a.base, refsha, a.thorough)
            if decision == "dead" and a.apply:
                ok, why, head = close(n, head, path, not a.no_comment, refsha)
                decision, reason = ("closed", why) if ok else ("closed?", why) if ok is None else ("keep", why)
                closed += ok is not False
                if ok is None:
                    STOP.setdefault("why", "unconfirmed close")
            elif decision == "dead":
                if main_still_agrees(refsha, n, path):
                    decision = "would close"
                else:
                    decision, reason = "keep", "main changed or comparison incomplete: refresh --base"
        except RateLimited as e:
            decision, reason, STOP["why"] = "keep", f"rate limited, stopping: {e.args[0]}", "rate limited"
        except Doubt as e:
            decision, path, reason = "keep", "", f"doubt: {e.args[0]}"
        except (KeyError, TypeError, AttributeError) as e:
            decision, path, reason = "keep", "", f"doubt: unexpected answer ({e!r})"
        counts[decision] = counts.get(decision, 0) + 1
        if decision != "none":
            print(f"{n}\t{tsv(head or '')}\t{tsv(path)}\t{decision}: {tsv(reason)}",
                  flush=True)
        if STOP.get("why"):
            counts["stopped: " + STOP["why"]] = 1
            break
    counts["listed"] = sum(v for k, v in counts.items() if not k.startswith("stopped"))
    for k in sorted(counts):
        print(f"{k}\t{counts[k]}", file=sys.stderr)
    return counts


def tsv(x):
    """A field of the report: control characters (tab, newline, escape) from a pull request's file name escaped."""
    return re.sub(r"[\x00-\x1f\x7f]", lambda m: "\\x%02x" % ord(m.group()), str(x))


def failed(counts):
    """A run that stopped early (listing, rate limit, hold list) is a failure for cron; the --limit stop is not."""
    return bool(counts.get("closed?")) or any(k.startswith("stopped") and k != "stopped at limit" for k in counts)


if __name__ == "__main__":
    sys.exit(1 if failed(main()) else 0)
