#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

echo "=== 1. Verifying SHA256SUMS ==="
shasum -a 256 -c SHA256SUMS

echo "=== 2. Running stock Python 3.9+ stdlib verifier with --selftest ==="
/usr/bin/python3 -B verify_proj13_complete_r10.py --selftest
