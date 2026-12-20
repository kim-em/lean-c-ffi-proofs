#!/usr/bin/env bash
# The source half of the forbidden-construct audit (PLAN.md, *Proofs*):
# no `sorry`, `axiom`, `opaque`, `@[extern]`, `@[implemented_by]` or
# native evaluation in the Lean sources of `c/` and `bridge/`, and the
# licence header on every Lean file (scripts/audit_source.py). Fails if it
# cannot list or scan the sources. Brought over from lean-object-model's
# scripts/audit.sh, which covered `c/` before the split.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
listing=$(git ls-files --cached --others --exclude-standard '*.lean') || { echo "audit: cannot list the sources"; exit 2; }
mapfile -t files < <(grep -E '^(c|bridge)/' <<<"$listing" | sort -u)
[ "${#files[@]}" -gt 0 ] || { echo "audit: no Lean sources found"; exit 2; }
python3 -I scripts/audit_source.py "${files[@]}"
echo "audit: ${#files[@]} files clean"
