#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

echo "[1/6] Checking SHA256SUMS..."
shasum -a 256 -c SHA256SUMS

echo "[2/6] Checking -O assertion guards fail closed..."
! python3 -O verify_real_exact.py certs/cert_real9_plus0.json 2>/dev/null
! python3 -O independent_real_check.py certs/cert_real9_plus0.json 2>/dev/null
! python3 -O verify_e57_8of9.py certs/cert_e57_8of9_clique6.json 2>/dev/null
! python3 -O independent_e57_check.py certs/cert_e57_8of9_clique6.json 2>/dev/null
! python3 -O reconcile_results.py 2>/dev/null
echo "  All 5 -O guards rejected execution."

echo "[3/6] Verifying 14 real integer Z certificates (Sylvester + --selftest + --check-real9-orbits)..."
python3 -B verify_real_exact.py --selftest --check-real9-orbits certs/cert_real*.json certs/cert_rev_real5x11.json

echo "[4/6] Independent zero-shared-import verification of 14 real certificates (exact Fraction LDL^T)..."
python3 -B independent_real_check.py certs/cert_real*.json certs/cert_rev_real5x11.json

echo "[5/6] Verifying E57 8-of-9 Z[sqrt(-3)] 6-clique certificate (Sylvester + --selftest + independent Q(sqrt(-3)) LDL^T)..."
python3 -B verify_e57_8of9.py --selftest certs/cert_e57_8of9_clique6.json
python3 -B independent_e57_check.py certs/cert_e57_8of9_clique6.json

echo "[6/6] Reconciling on-disk JSON/JSONL result summaries..."
python3 -B reconcile_results.py

echo "ALL VERIFICATION CHECKS PASSED."
