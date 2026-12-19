#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|sorryAx|unsafe|implemented_by|native_decide)([^[:alnum:]_]|$)' Kropholler/*.lean Kropholler.lean Audit.lean Route.lean; then
  exit 1
fi
lake build
lake env lean Route.lean
lake env lean Audit.lean | tee audit.txt
python3 - <<'PY'
import re
from pathlib import Path
audit = Path("audit.txt").read_text()
targets = re.findall(r"^#print axioms (\S+)",Path("Audit.lean").read_text(),re.M)
for target in targets:
    match = re.search(r"'" + re.escape(target) + r"' depends on axioms:\s*\[([^\]]*)\]",audit)
    if not match:
        if f"'{target}' does not depend on any axioms" in audit: continue
        raise SystemExit(f"Missing audit for {target}")
    unexpected = {a.strip() for a in match[1].split(",")} - {"propext","Classical.choice","Quot.sound"}
    if unexpected: raise SystemExit(f"{target} uses {unexpected}")
print(f"Checked {len(targets)} declarations against the standard axiom allowlist.")
PY
