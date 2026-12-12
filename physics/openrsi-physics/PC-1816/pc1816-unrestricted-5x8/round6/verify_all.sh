#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1

R6_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "${R6_DIR}/.." && pwd)"
now_s() { python3 -B -c 'import time; print(f"{time.time():.6f}")'; }
diff_s() { python3 -B -c "import time; print(f'{time.time() - float(\"$1\"):.2f}')"; }

T_START="$(now_s)"

echo "=== [1/9] Protected prior checksums (292 files: followup, round3, round4/*, round5/*) ==="
TS="$(now_s)"
PRIOR_TOT=0
for d in followup round3 round4/proj13 round4/lib8to11 round4/rigidity4 round5/proj13 round5/lib8to11 round5/rigidity4; do
  n="$(wc -l < "${ROOT_DIR}/${d}/SHA256SUMS" | tr -d ' ')"
  (cd "${ROOT_DIR}/${d}" && shasum -a 256 -c SHA256SUMS >/dev/null)
  echo "  OK: ${d}/SHA256SUMS (${n}/${n})"
  PRIOR_TOT=$((PRIOR_TOT + n))
done
if [ "${PRIOR_TOT}" -ne 292 ]; then
  echo "ERROR: expected 292 prior SHA-256 entries, got ${PRIOR_TOT}" >&2
  exit 1
fi
T_PRIOR="$(diff_s "${TS}")"
echo "  Stage [1/9] done in ${T_PRIOR}s (${PRIOR_TOT}/292 OK)"

echo "=== [2/9] Track proj13 exact verifier suite (51/51 SHA-256 + 22 .lrat.gz + 12 distinct_sos + 82 neg ctrls) ==="
TS="$(now_s)"
bash "${R6_DIR}/proj13/verify_all.sh"
T_P13="$(diff_s "${TS}")"
echo "  Stage [2/9] proj13/verify_all.sh done in ${T_P13}s"

echo "=== [3/9] Track lib8to11 exact verifier suite (35/35 SHA-256 + 10 shards + 4 G-splits + 82 neg ctrls) ==="
TS="$(now_s)"
bash "${R6_DIR}/lib8to11/verify_all.sh"
T_L8="$(diff_s "${TS}")"
echo "  Stage [3/9] lib8to11/verify_all.sh done in ${T_L8}s"

echo "=== [4/9] Track rigidity4 exact verifier suite (17/17 SHA-256 + 6D C6-U3 + local + O_Cabello/R5_zy + 51 neg ctrls) ==="
TS="$(now_s)"
bash "${R6_DIR}/rigidity4/verify_all.sh"
T_R4="$(diff_s "${TS}")"
echo "  Stage [4/9] rigidity4/verify_all.sh done in ${T_R4}s"

echo "=== [5/9] Track rigidity_c2 exact verifier suite (19/19 SHA-256 + sharp f_C2<=1 deg-5 SOS + 30 neg ctrls) ==="
TS="$(now_s)"
bash "${R6_DIR}/rigidity_c2/verify_all.sh"
T_C2="$(diff_s "${TS}")"
echo "  Stage [5/9] rigidity_c2/verify_all.sh done in ${T_C2}s"

echo "=== [6/9] Independent skeptic audit: proj13 (zero shared imports, 20 CLI hostile ctrls) ==="
TS="$(now_s)"
python3 -B "${R6_DIR}/verify/audit_proj13.py"
T_AP13="$(diff_s "${TS}")"
echo "  Stage [6/9] audit_proj13.py done in ${T_AP13}s"

echo "=== [7/9] Independent skeptic audit: lib8to11 (zero shared imports, 6x6 Bareiss, 34 CLI hostile ctrls) ==="
TS="$(now_s)"
python3 -B "${R6_DIR}/verify/audit_lib8to11.py"
T_AL8="$(diff_s "${TS}")"
echo "  Stage [7/9] audit_lib8to11.py done in ${T_AL8}s"

echo "=== [8/9] Independent skeptic audit: rigidity4 (zero shared imports, 12 CLI hostile ctrls) ==="
TS="$(now_s)"
python3 -B "${R6_DIR}/verify/audit_rigidity4.py"
T_AR4="$(diff_s "${TS}")"
echo "  Stage [8/9] audit_rigidity4.py done in ${T_AR4}s"

echo "=== [9/9] Independent skeptic audit: rigidity_c2 (zero shared imports, 16 CLI hostile ctrls) ==="
TS="$(now_s)"
python3 -B "${R6_DIR}/verify/audit_rigidity_c2.py"
T_AC2="$(diff_s "${TS}")"
echo "  Stage [9/9] audit_rigidity_c2.py done in ${T_AC2}s"

R6_TOT=0
for d in proj13 lib8to11 rigidity4 rigidity_c2; do
  n="$(wc -l < "${R6_DIR}/${d}/SHA256SUMS" | tr -d ' ')"
  R6_TOT=$((R6_TOT + n))
done
ALL_TOT=$((PRIOR_TOT + R6_TOT))
if [ "${ALL_TOT}" -ne 414 ]; then
  echo "ERROR: expected 414 total SHA-256 entries, got ${ALL_TOT}" >&2
  exit 1
fi

BAD_FILES="$(find "${R6_DIR}" \( -name '__pycache__' -o -name '*.pyc' -o -name '*.pyo' -o -name '*.so' -o -name '*.dylib' -o -name '*.tmp' \) -print)"
if [ -n "${BAD_FILES}" ]; then
  echo "ERROR: Forbidden cache/binary/temp artifacts under round6/:" >&2
  echo "${BAD_FILES}" >&2
  exit 1
fi

ELAPSED="$(diff_s "${T_START}")"
echo "=== STAGE TIMINGS: prior=${T_PRIOR}s | proj13=${T_P13}s lib8to11=${T_L8}s rigidity4=${T_R4}s rigidity_c2=${T_C2}s | audit_proj13=${T_AP13}s audit_lib8to11=${T_AL8}s audit_rigidity4=${T_AR4}s audit_rigidity_c2=${T_AC2}s ==="
echo "=== ALL ROUND 6 EXACT VERIFIERS (245/245 NEG CTRLS), INDEPENDENT AUDITS (82/82 CLI CTRLS), HYGIENE, AND ${ALL_TOT}/414 SHA-256 CHECKSUMS PASSED (${ELAPSED}s) ==="
