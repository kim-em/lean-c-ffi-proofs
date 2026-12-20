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
# bridge/c/ or bridge/ (as scripts/check-c.sh does for `c`); an existing
# file is never rewritten (one that cannot be parsed, or a local binding
# without `usr`, stops the check). The records
# hash those headers, so another host's headers are a drift.
set -euo pipefail
unset CFRONTEND_ROOTS
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/bridge"
# The lean.h units are the fixtures as written: bridge/c/src's copies must
# be c/csrc/src's, byte for byte (their ASTs and records stay separate).
for f in fnv1a.c siphash13.c; do
  cmp -s "c/src/$f" "$root/c/csrc/src/$f" || { echo "bridge/c/src/$f differs from c/csrc/src/$f"; exit 1; }
done
# Whether `usr` is bound, by the local binding or a roots file: exit 0 if
# so, 1 if not, 2 (and stop) if one of the files cannot be read or parsed,
# which is left as it is.
set +e
python3 -I - c/lean.local.json c/cfrontend-roots.local.json cfrontend-roots.local.json <<'PY'
import json, os, sys
bound = False
for f in sys.argv[1:]:
    if not os.path.lexists(f):
        continue
    try:
        roots = json.load(open(f)).get("roots", {})
    except Exception as e:
        print(f"check-bridge: cannot read the roots file bridge/{f}: {e}", file=sys.stderr)
        sys.exit(2)
    bound = bound or (isinstance(roots, dict) and "usr" in roots)
sys.exit(0 if bound else 1)
PY
st=$?
set -e
[ "$st" -le 1 ] || exit 1
if [ "$st" -eq 1 ]; then
  [ ! -e c/lean.local.json ] && [ ! -L c/lean.local.json ] || { echo "check-bridge: bridge/c/lean.local.json binds no usr; add it there"; exit 1; }
  python3 -I - "${LEANFFI_C_USR_INCLUDE:-/usr/include}" > c/lean.local.json <<'PY'
import json, sys
print(json.dumps({"format": "cfrontend/roots", "version": 1, "roots": {"usr": sys.argv[1]}}))
PY
fi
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
