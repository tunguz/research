#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"

echo "[1/3] Checking SHA256SUMS..."
shasum -a 256 -c SHA256SUMS >/dev/null
echo "[PASS] All SHA-256 checksums match ($(wc -l < SHA256SUMS | tr -d ' ') files)."

echo "[2/3] Checking that python3 -O is rejected..."
if python3 -O -B verify_round5.py >/dev/null 2>&1; then
  echo "ERROR: verify_round5.py unexpectedly succeeded under -O!" >&2
  exit 1
fi
echo "[PASS] python3 -O rejected with nonzero exit code."

echo "[3/3] Running standalone stdlib exact verifier (--selftest + certs + Z^3 witnesses + all 26 LRAT proofs)..."
python3 -B verify_round5.py \
  --selftest \
  --certs-dir certs \
  --z3-witnesses results/exact_onb_witnesses_Z3.json \
  proofs/*.json.gz
