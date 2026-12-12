#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

R7_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "${R7_DIR}/.." && pwd)"
now_s() { python3 -B -c 'import time; print(f"{time.time():.6f}")'; }
diff_s() { python3 -B -c "import time; print(f'{time.time() - float(\"$1\"):.2f}')"; }

T_START="$(now_s)"

echo "=== [1/9] Protected prior checksums (414 files: followup, round3, round4/*, round5/*, round6/*) ==="
TS="$(now_s)"
PRIOR_TOT=0
for d in \
  followup \
  round3 \
  round4/proj13 round4/lib8to11 round4/rigidity4 \
  round5/proj13 round5/lib8to11 round5/rigidity4 \
  round6/proj13 round6/lib8to11 round6/rigidity4 round6/rigidity_c2
do
  n="$(wc -l < "${ROOT_DIR}/${d}/SHA256SUMS" | tr -d ' ')"
  (cd "${ROOT_DIR}/${d}" && shasum -a 256 -c SHA256SUMS >/dev/null)
  echo "  OK: ${d}/SHA256SUMS (${n}/${n})"
  PRIOR_TOT=$((PRIOR_TOT + n))
done
if [ "${PRIOR_TOT}" -ne 414 ]; then
  echo "ERROR: expected 414 prior SHA-256 entries, got ${PRIOR_TOT}" >&2
  exit 1
fi
T_PRIOR="$(diff_s "${TS}")"
echo "  Stage [1/9] done in ${T_PRIOR}s (${PRIOR_TOT}/414 OK)"

echo "=== [2/9] Track real2 exact verifier suite (11/11 SHA-256 + 22 orbits -> 80/80 + 66 neg ctrls) ==="
TS="$(now_s)"
bash "${R7_DIR}/real2/verify_all.sh"
T_REAL2="$(diff_s "${TS}")"
echo "  Stage [2/9] real2/verify_all.sh done in ${T_REAL2}s"

echo "=== [3/9] Track hybrids exact verifier suite (12/12 SHA-256 + 4 orbits -> 279/279 + 93 neg ctrls) ==="
TS="$(now_s)"
bash "${R7_DIR}/hybrids/verify_all.sh"
T_HYB="$(diff_s "${TS}")"
echo "  Stage [3/9] hybrids/verify_all.sh done in ${T_HYB}s"

echo "=== [4/9] Track fourier7 exact verifier suite (7/7 SHA-256 + all-state min=f_cov=7 + 30 neg ctrls) ==="
TS="$(now_s)"
bash "${R7_DIR}/fourier7/verify_all.sh"
T_F7="$(diff_s "${TS}")"
echo "  Stage [4/9] fourier7/verify_all.sh done in ${T_F7}s"

echo "=== [5/9] Track t5_step6 exact verifier suite (4/4 SHA-256 + T5 step 6 + §1 suite + 30 neg ctrls) ==="
TS="$(now_s)"
bash "${R7_DIR}/t5_step6/verify_all.sh"
T_T5="$(diff_s "${TS}")"
echo "  Stage [5/9] t5_step6/verify_all.sh done in ${T_T5}s"

echo "=== [6/9] Independent skeptic audit: real2 (zero shared imports, rev LDL^T, 26 CLI hostile ctrls) ==="
TS="$(now_s)"
python3 -B "${R7_DIR}/verify/audit_real2.py"
T_AREAL2="$(diff_s "${TS}")"
echo "  Stage [6/9] audit_real2.py done in ${T_AREAL2}s"

echo "=== [7/9] Independent skeptic audit: hybrids (zero shared imports, 6x6 Bareiss, 32 CLI hostile ctrls) ==="
TS="$(now_s)"
python3 -B "${R7_DIR}/verify/audit_hybrids.py"
T_AHYB="$(diff_s "${TS}")"
echo "  Stage [7/9] audit_hybrids.py done in ${T_AHYB}s"

echo "=== [8/9] Independent skeptic audit: fourier7 (zero shared imports, 6x6 Bareiss, 34 CLI hostile ctrls) ==="
TS="$(now_s)"
python3 -B "${R7_DIR}/verify/audit_fourier7.py"
T_AF7="$(diff_s "${TS}")"
echo "  Stage [8/9] audit_fourier7.py done in ${T_AF7}s"

echo "=== [9/9] Independent skeptic audit: t5_step6 (zero shared imports, Q Nullstellensatz, 9 CLI hostile ctrls) ==="
TS="$(now_s)"
python3 -B "${R7_DIR}/verify/audit_t5_step6.py"
T_AT5="$(diff_s "${TS}")"
echo "  Stage [9/9] audit_t5_step6.py done in ${T_AT5}s"

R7_TOT=0
for d in real2 hybrids fourier7 t5_step6; do
  n="$(wc -l < "${R7_DIR}/${d}/SHA256SUMS" | tr -d ' ')"
  R7_TOT=$((R7_TOT + n))
done
ALL_TOT=$((PRIOR_TOT + R7_TOT))
if [ "${R7_TOT}" -ne 34 ] || [ "${ALL_TOT}" -ne 448 ]; then
  echo "ERROR: expected 34 R7 / 448 total SHA-256 entries, got ${R7_TOT} / ${ALL_TOT}" >&2
  exit 1
fi

BAD_FILES="$(find "${R7_DIR}" \( -name '__pycache__' -o -name '*.pyc' -o -name '*.pyo' -o -name '*.so' -o -name '*.dylib' -o -name '*.tmp' \) -print)"
if [ -n "${BAD_FILES}" ]; then
  echo "ERROR: Forbidden cache/binary/temp artifacts under round7/:" >&2
  echo "${BAD_FILES}" >&2
  exit 1
fi

ELAPSED="$(diff_s "${T_START}")"
echo "=== STAGE TIMINGS: prior=${T_PRIOR}s | real2=${T_REAL2}s hybrids=${T_HYB}s fourier7=${T_F7}s t5_step6=${T_T5}s | audit_real2=${T_AREAL2}s audit_hybrids=${T_AHYB}s audit_fourier7=${T_AF7}s audit_t5_step6=${T_AT5}s ==="
echo "=== ALL ROUND 7 EXACT VERIFIERS (219/219 NEG CTRLS), INDEPENDENT AUDITS (101/101 CLI CTRLS), HYGIENE, AND ${ALL_TOT}/448 SHA-256 CHECKSUMS PASSED (${ELAPSED}s) ==="
