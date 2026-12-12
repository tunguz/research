#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"

echo "=== [1/3] Checking SHA256SUMS ==="
shasum -a 256 -c SHA256SUMS >/dev/null
echo "[PASS] SHA256SUMS ($(wc -l < SHA256SUMS | tr -d ' ') files OK)."

echo "=== [2/3] Checking -O optimization rejection ==="
if python3 -O -B verify_round6.py >/dev/null 2>&1; then
  echo "[FAIL] verify_round6.py accepted -O!" >&2
  exit 1
fi
echo "[PASS] verify_round6.py rejects -O (assertions required)."

echo "=== [3/3] Replaying exact certs, algebraic witnesses, classic KS controls, streaming LRAT proofs, and negative controls ==="
python3 -B verify_round6.py \
  --selftest \
  --certs-dir certs \
  --witnesses results/exact_onb_witnesses_r6.json \
  proofs/*.lrat.gz
