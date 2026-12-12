#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

echo "=== 1. Checksums ==="
shasum -a 256 -c SHA256SUMS

echo "=== 2. Track 1 primary exact verifier (Z[sqrt(-3)] + negative controls) ==="
python3 verify_ext_all_states.py --selftest \
  certs/cert_10_19.json \
  certs/cert_11_0_10.json \
  certs/cert_11_10_15.json \
  certs/cert_11_10_14.json \
  certs/cert_11_10_18.json

echo "=== 3. Track 1 independent skeptic verifier (Z[omega], zero shared imports) ==="
python3 independent_skeptic_check.py \
  certs/cert_10_19.json \
  certs/cert_11_0_10.json \
  certs/cert_11_10_15.json \
  certs/cert_11_10_14.json \
  certs/cert_11_10_18.json

echo "=== 4. Track 2 exact 4-basis SOS lemma and 15-vertex 6x7 core ==="
python3 verify_proj13_lemmas.py

echo "ALL ROUND 3 EXACT CHECKS PASSED."
