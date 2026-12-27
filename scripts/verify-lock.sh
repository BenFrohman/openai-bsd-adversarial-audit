#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/verify_truth_gate.py
lake build
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake env lean AxiomAudit.lean > "$log"
python3 scripts/verify_truth_gate.py --axiom-log "$log"
