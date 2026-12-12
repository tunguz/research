#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "$0")"
unset PYTHONOPTIMIZE

if command -v sha256sum >/dev/null; then
    sha256sum -c SHA256SUMS
else
    shasum -a 256 -c SHA256SUMS
fi

python3 -B registry_audit/verify.py
python3 -B cabello_neighbourhood/verify.py --self-test
python3 -B shared_ray_exclusions/verify_shared_ray_exclusions.py
echo "Round 12 registry and both exact verifiers passed."
