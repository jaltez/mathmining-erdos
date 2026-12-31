#!/usr/bin/env bash
# Upstream-bridge check for Erdős #153.
#  1. Compiles the genuine upstream module FormalConjectures/ErdosProblems/153.lean to an .olean
#     (if absent) inside the pinned formal-conjectures checkout.
#  2. Compiles lean/UPSTREAM_BRIDGE_153.lean, which proves by `rfl` that the verbatim copy
#     Erdos153Upstream.f equals the genuine upstream constant Erdos153.f.
#  3. Writes verify/upstream_bridge_report.json (verdict accepted/rejected + axiom audit lines).
#
# Usage: bash verify/check_upstream_bridge.sh [FC_DIR]
#   FC_DIR defaults to $FC_DIR_OVERRIDE, then $FORMAL_CONJECTURES_DIR (from .env).
set -euo pipefail
REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
PD="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
if [[ -z "${1:-}" ]]; then
  if [[ -z "${FC_DIR_OVERRIDE:-}" && -f "$REPO_ROOT/.env" ]]; then
    set -a; # shellcheck disable=SC1091
    source "$REPO_ROOT/.env"; set +a
  fi
  FC_DIR="${FC_DIR_OVERRIDE:-${FORMAL_CONJECTURES_DIR:?FORMAL_CONJECTURES_DIR not set}}"
else
  FC_DIR="$1"
fi
export PATH="$HOME/.elan/bin:$PATH"
OLEAN="$FC_DIR/.lake/build/lib/lean/FormalConjectures/ErdosProblems/153.olean"
mkdir -p "$(dirname "$OLEAN")"
LOG="$(mktemp)"; OLOG="$(mktemp)"; trap 'rm -f "$LOG" "$OLOG"' EXIT
# The upstream conjecture file itself carries the `sorry` of the open conjecture `erdos_153`;
# its build log is kept separate so it cannot pollute the bridge audit below.
if [[ ! -f "$OLEAN" ]]; then
  (cd "$FC_DIR" && timeout 900 lake env lean -o "$OLEAN" FormalConjectures/ErdosProblems/153.lean) >>"$OLOG" 2>&1 || true
fi
TMP="$FC_DIR/.mathmining_check/UpstreamBridge_$$.lean"
mkdir -p "$FC_DIR/.mathmining_check"; cp "$PD/lean/UPSTREAM_BRIDGE_153.lean" "$TMP"
set +e
(cd "$FC_DIR" && timeout 900 lake env lean "$TMP") >>"$LOG" 2>&1
RC=$?
set -e
rm -f "$TMP"
python3 - "$RC" "$LOG" "$FC_DIR" "$OLEAN" "$PD/verify/upstream_bridge_report.json" <<'PYEOF'
import json, re, sys, pathlib, datetime
rc, log, fc_dir, olean, out = sys.argv[1:]
rc = int(rc)
text = pathlib.Path(log).read_text(encoding="utf-8", errors="replace")
errors = [l for l in text.splitlines() if ": error" in l]
ax_lines = [l for l in text.splitlines() if "depends on axioms" in l]
allowed = {"propext", "Classical.choice", "Quot.sound"}
bad = []
for l in ax_lines:
    m = re.search(r"\[(.*?)\]", l)
    if m and any(a.strip() not in allowed for a in m.group(1).split(",") if a.strip()):
        bad.append(l)
ok = rc == 0 and not errors and not bad and len(ax_lines) == 3 and "sorry" not in text
rep = {
    "checked_at": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    "verdict": "accepted" if ok else "rejected",
    "lean_exit_code": int(rc),
    "upstream_module": "FormalConjectures.ErdosProblems.153 (google-deepmind/formal-conjectures)",
    "formal_conjectures_dir": fc_dir,
    "upstream_olean_present": pathlib.Path(olean).exists(),
    "bridge_file": "lean/UPSTREAM_BRIDGE_153.lean",
    "axiom_audit_lines": ax_lines,
    "errors": errors[:20],
}
pathlib.Path(out).write_text(json.dumps(rep, indent=2) + "\n")
print(json.dumps(rep, indent=2))
sys.exit(0 if ok else 1)
PYEOF
