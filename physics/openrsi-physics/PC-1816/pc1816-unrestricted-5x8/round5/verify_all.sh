#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

R5_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "${R5_DIR}/.." && pwd)"
T_START="$(python3 -B -c 'import time; print(f"{time.time():.6f}")')"

echo "=== [1/7] Protected prior checksums (181 files: followup, round3, round4/*) ==="
for d in followup round3 round4/proj13 round4/lib8to11 round4/rigidity4; do
  n="$(wc -l < "${ROOT_DIR}/${d}/SHA256SUMS" | tr -d ' ')"
  (cd "${ROOT_DIR}/${d}" && shasum -a 256 -c SHA256SUMS >/dev/null)
  echo "  OK: ${d}/SHA256SUMS (${n}/${n})"
done

echo "=== [2/7] Track proj13 exact verifier suite (49/49 SHA-256 + 26 LRAT proofs + 3 cores) ==="
bash "${R5_DIR}/proj13/verify_all.sh"

echo "=== [3/7] Track lib8to11 exact verifier suite (46/46 SHA-256 + 9 bundles double-verified) ==="
bash "${R5_DIR}/lib8to11/verify_all.sh"

echo "=== [4/7] Track rigidity4 exact verifier suite (16/16 SHA-256 + 4 exact verifiers) ==="
bash "${R5_DIR}/rigidity4/verify_all.sh"

echo "=== [5/7] Independent skeptic audit: proj13 (zero shared imports) ==="
python3 -B "${R5_DIR}/verify/audit_proj13.py"

echo "=== [6/7] Independent skeptic audit: lib8to11 (zero shared imports) ==="
python3 -B "${R5_DIR}/verify/audit_lib8to11.py"

echo "=== [7/7] Independent skeptic audit: rigidity4 (zero shared imports) ==="
python3 -B "${R5_DIR}/verify/audit_rigidity4.py"

ELAPSED="$(python3 -B -c "import time; print(f'{time.time() - ${T_START}:.2f}')")"
echo "=== ALL ROUND 5 EXACT VERIFIERS, INDEPENDENT AUDITS, AND 292/292 SHA-256 CHECKSUMS PASSED (${ELAPSED}s) ==="
