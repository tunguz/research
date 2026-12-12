#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

R4_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "${R4_DIR}/.." && pwd)"
T_START="$(python3 -B -c 'import time; print(f"{time.time():.6f}")')"

echo "=== [1/8] Protected checksums: followup/SHA256SUMS & round3/SHA256SUMS ==="
(cd "${ROOT_DIR}/followup" && shasum -a 256 -c SHA256SUMS)
(cd "${ROOT_DIR}/round3" && shasum -a 256 -c SHA256SUMS)

echo "=== [2/8] Track proj13 exact verifier suite ==="
bash "${R4_DIR}/proj13/verify_all.sh"

echo "=== [3/8] Track lib8to11 exact verifier suite ==="
bash "${R4_DIR}/lib8to11/verify_all.sh"

echo "=== [4/8] Track rigidity4 checksums ==="
(cd "${R4_DIR}/rigidity4" && shasum -a 256 -c SHA256SUMS)

echo "=== [5/8] Track rigidity4 exact verifier suite ==="
bash "${R4_DIR}/rigidity4/verify_all.sh"

echo "=== [6/8] Independent skeptic audit: proj13 ==="
python3 -B "${R4_DIR}/verify/audit_proj13.py"

echo "=== [7/8] Independent skeptic audit: lib8to11 ==="
python3 -B "${R4_DIR}/verify/audit_lib8to11.py"

echo "=== [8/8] Independent skeptic audit: rigidity4 ==="
python3 -B "${R4_DIR}/verify/audit_rigidity4.py"

ELAPSED="$(python3 -B -c "import time; print(f'{time.time() - ${T_START}:.2f}')")"
echo "=== ALL ROUND 4 EXACT VERIFIERS, INDEPENDENT AUDITS, AND PROTECTED CHECKSUMS PASSED (${ELAPSED}s) ==="
