#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
echo "==> Checking SHA-256 checksums..."
shasum -a 256 -c SHA256SUMS >/dev/null
echo "[PASS] SHA256SUMS verified."
echo "==> Checking that python3 -O is rejected..."
if python3 -O verify_proj13_certs.py >/dev/null 2>&1; then
  echo "FAIL: python3 -O was accepted!" >&2
  exit 1
fi
echo "[PASS] python3 -O properly rejected."
echo "==> Replaying all 65 exact certificates + lemmas + E57/Cabello controls + 426 negative controls..."
python3 verify_proj13_certs.py --selftest --check-sources certs/*.json
