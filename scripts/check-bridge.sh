#!/usr/bin/env bash
# The bridge's check: build it, then elaborate bridge/Axioms.lean (its
# `#print axioms` of the results) and fail unless every result depends on
# the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
#
# `c/lean.json`'s units (`Examples/Fnv1aLeanH.lean`) include lean.h, which
# reaches the host's C library headers: the root `usr`, bound by
# bridge/c/lean.local.json, which is not checked in. It is written here,
# to $LEANFFI_C_USR_INCLUDE (default /usr/include), unless `usr` is bound
# already: by that file or by a roots file `cfrontend-roots.local.json` in
# bridge/c/ or bridge/ (as scripts/check-c.sh does for `c`). The records
# hash those headers, so they must be the recorded ones (CI's image's):
# another host's headers are a drift, which the build reports. To use
# other headers, edit `usr` in the file that binds it (an existing binding
# is never rewritten, $LEANFFI_C_USR_INCLUDE included).
set -euo pipefail
unset CFRONTEND_ROOTS
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/bridge"
# The lean.h units are the fixtures as written: bridge/c/src's copies must
# be c/csrc/src's, byte for byte, frozen under the same manifest (their
# ASTs and records stay separate).
python3 -I - "$root" <<'PY'
import sys
root = sys.argv[1]
for a, b in [(f"bridge/c/src/{f}", f"c/csrc/src/{f}") for f in ("fnv1a.c", "siphash13.c")] + \
        [("bridge/c/lean.json", "c/csrc/lean.json")]:
    if open(f"{root}/{a}", "rb").read() != open(f"{root}/{b}", "rb").read():
        sys.exit(f"{a} differs from {b}")
PY
# Bind `usr` unless it is bound, by the local binding or a roots file. An
# existing file is never rewritten: one that is not a regular file or
# cannot be parsed, or a local binding without `usr`, stops the check;
# the local binding is published atomically and never over another, so a
# concurrent check's is kept.
python3 -I - "${LEANFFI_C_USR_INCLUDE:-/usr/include}" c/lean.local.json c/cfrontend-roots.local.json cfrontend-roots.local.json <<'PY'
import json, os, stat, sys
usr, files = sys.argv[1], sys.argv[2:]
def roots(f):
    try:
        if not stat.S_ISREG(os.stat(f).st_mode):
            sys.exit(f"check-bridge: the roots file bridge/{f} is not a regular file")
        r = json.load(open(f)).get("roots", {})
        return r if isinstance(r, dict) else {}
    except (OSError, ValueError, AttributeError) as e:
        sys.exit(f"check-bridge: cannot read the roots file bridge/{f}: {e}")
present = [f for f in files if os.path.lexists(f)]
if any("usr" in roots(f) for f in present):
    sys.exit(0)
if files[0] in present:
    sys.exit(f"check-bridge: bridge/{files[0]} binds no usr; add it there")
# Written in full to a temporary file, then published with link(2), which
# never replaces an existing file: a concurrent check sees no binding or a
# whole one.
import tempfile
fd, tmp = tempfile.mkstemp(dir=os.path.dirname(files[0]), prefix=".lean.local.json.")
try:
    # mkstemp makes the file 0600; a binding is ordinary configuration
    # (CI's cache step, run as another user, hashes bridge/c/).
    os.chmod(tmp, 0o644)
    with os.fdopen(fd, "w") as out:
        out.write(json.dumps({"format": "cfrontend/roots", "version": 1, "roots": {"usr": usr}}) + "\n")
    try:
        os.link(tmp, files[0])
    except FileExistsError:
        pass  # published meanwhile by another check: the frontend reads it as it is
finally:
    os.unlink(tmp)
PY
lake build
# `lake lean` leaves a file in $TMPDIR on every call (leanprover/lean4#17238).
tmp=$(mktemp -d -p /var/tmp lffi-bridge-axioms.XXXXXX); trap 'rm -rf "$tmp"' EXIT
TMPDIR="$tmp" lake lean Axioms.lean > "$tmp/out.txt" 2>&1 || { cat "$tmp/out.txt"; exit 1; }
expected=$(grep -c '^#print axioms' Axioms.lean || true)
[ "$expected" -gt 0 ] || { echo "bridge axioms: Axioms.lean prints no axioms"; exit 1; }
python3 -I - "$tmp/out.txt" "$expected" <<'PY'
import re, sys
out, expected = open(sys.argv[1]).read(), int(sys.argv[2])
std = {"propext", "Classical.choice", "Quot.sound"}
results = re.findall(r"^'(\S+)'\s+(depends\s+on\s+axioms:\s*\[([^\]]*)\]|does\s+not\s+depend\s+on\s+any\s+axioms)", out, re.M)
bad = [(n, a) for n, _, a in results if set(x.strip() for x in a.split(",") if x.strip()) - std]
for n, a in bad:
    print(f"bridge axioms: {n} depends on [{' '.join(a.split())}]")
if len(results) != expected:
    print(f"bridge axioms: {len(results)} results printed, {expected} expected"); print(out); sys.exit(1)
if bad:
    sys.exit(1)
print(f"bridge axioms: {len(results)} results, standard axioms only")
PY
