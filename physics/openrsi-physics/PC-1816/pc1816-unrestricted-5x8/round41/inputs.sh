#!/usr/bin/env bash
# Independent certificates used by Round 41, and the separate marginal result.
set -euo pipefail
cd "$(dirname "$0")"
unset PYTHONOPTIMIZE
python_bin="${PYTHON:-python3}"
"$python_bin" -B region.py --check
"$python_bin" -B ../round38/single/verify.py
"$python_bin" -B ../round38/plane/verify.py
"$python_bin" -B ../round40/upper/verify.py
"$python_bin" -B upper/verify.py
"$python_bin" -B point/verify.py
"$python_bin" -B ../round40/main/verify.py
echo 'PASS earlier population and spectral results, Round 41 upper range and marginal test.'
