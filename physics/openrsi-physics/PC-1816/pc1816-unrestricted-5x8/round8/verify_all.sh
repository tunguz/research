#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export PATH="/usr/bin:/bin:/usr/sbin:/sbin:${PATH}"

PY="/usr/bin/python3"
if [ ! -x "${PY}" ]; then
  echo "ERROR: stock ${PY} not found" >&2
  exit 1
fi

R8_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "${R8_DIR}/.." && pwd)"
now_s() { "${PY}" -B -c 'import time; print(f"{time.time():.6f}")'; }
diff_s() { "${PY}" -B -c "import time; print(f'{time.time() - float(\"$1\"):.2f}')"; }
sum_s() { "${PY}" -B -c "import sys; print(f'{sum(float(x) for x in sys.argv[1:]):.2f}')" "$@"; }

check_frozen_scalars() {
  "${PY}" -B - "${ROOT_DIR}" <<'PYEOF'
import hashlib, os, sys

root = sys.argv[1]

def sha_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

res_path = os.path.join(root, "RESULTS.md")
with open(res_path, "rb") as f:
    res_data = f.read()
assert len(res_data) >= 48567, f"RESULTS.md shrunk to {len(res_data)} B (< 48567)"
res_pfx_sha = sha_bytes(res_data[:48567])
exp_res_sha = "d6987170924d7085ab4858b67cc065bbea7d5c30de60668a8b891a5ea508b84c"
assert res_pfx_sha == exp_res_sha, f"RESULTS.md[:48567] mismatch: {res_pfx_sha}"

ho_path = os.path.join(root, "HANDOFF.md")
with open(ho_path, "rb") as f:
    ho_data = f.read()
assert len(ho_data) == 27349, f"HANDOFF.md size mismatch: {len(ho_data)} != 27349"
ho_sha = sha_bytes(ho_data)
exp_ho_sha = "bb04a38d06e5473b5f24b7e995f491d19b610e30c8024d3d14ffbe7a1b419ca7"
assert ho_sha == exp_ho_sha, f"HANDOFF.md SHA-256 mismatch: {ho_sha}"

cegar_pins = {
    "nonmax/results/cegar_B8_state.json": "ba5c1bd4f80be4bec30d76b06021bb186c24f3e39b43677ff67e45b54917160c",
    "nonmax/results/cegar_P4B11_state.json": "4cef8b121959fccea67327d2ea04964c8ba0ec1b166bafd7d9d4bc64546953b4",
}
for rel, exp in cegar_pins.items():
    p = os.path.join(root, rel)
    with open(p, "rb") as f:
        got = sha_bytes(f.read())
    assert got == exp, f"{rel} SHA-256 mismatch: {got}"

print(f"  OK: RESULTS.md ({len(res_data)} B; [:48567] SHA-256 {res_pfx_sha[:12]}...)")
print(f"  OK: HANDOFF.md ({len(ho_data)} B; SHA-256 {ho_sha[:12]}...)")
print("  OK: nonmax/results/cegar_{B8,P4B11}_state.json (2/2)")
PYEOF
}

T_START="$(now_s)"
echo "=== PC-1816 Round 8 Unified Replay (Python: $("${PY}" -B --version)) ==="

echo "=== [1/18] Protected prior checksums (448 files across 16 manifests) + frozen pins ==="
TS="$(now_s)"
PRIOR_TOT=0
for d in \
  followup \
  round3 \
  round4/proj13 round4/lib8to11 round4/rigidity4 \
  round5/proj13 round5/lib8to11 round5/rigidity4 \
  round6/proj13 round6/lib8to11 round6/rigidity4 round6/rigidity_c2 \
  round7/real2 round7/hybrids round7/fourier7 round7/t5_step6
do
  n="$(wc -l < "${ROOT_DIR}/${d}/SHA256SUMS" | tr -d ' ')"
  (cd "${ROOT_DIR}/${d}" && shasum -a 256 -c SHA256SUMS >/dev/null)
  echo "  OK: ${d}/SHA256SUMS (${n}/${n})"
  PRIOR_TOT=$((PRIOR_TOT + n))
done
if [ "${PRIOR_TOT}" -ne 448 ]; then
  echo "ERROR: expected 448 prior SHA-256 entries, got ${PRIOR_TOT}" >&2
  exit 1
fi
check_frozen_scalars
T_PRIOR="$(diff_s "${TS}")"
echo "  Stage [1/18] done in ${T_PRIOR}s (${PRIOR_TOT}/448 prior SHA-256 + frozen pins OK)"

echo "=== [2/18] W1 Track synth_cont exact verifier suite (12/12 SHA-256, 38 neg ctrls) ==="
TS="$(now_s)"
bash "${R8_DIR}/synth_cont/verify_all.sh"
T_SYNTH="$(diff_s "${TS}")"
echo "  Stage [2/18] synth_cont/verify_all.sh done in ${T_SYNTH}s"

echo "=== [3/18] W1 Track m56_bounds exact verifier suite (10/10 SHA-256, 57 neg ctrls) ==="
TS="$(now_s)"
bash "${R8_DIR}/m56_bounds/verify_all.sh"
T_M56="$(diff_s "${TS}")"
echo "  Stage [3/18] m56_bounds/verify_all.sh done in ${T_M56}s"

echo "=== [4/18] W1 Track hunt_alg_povm exact verifier suite (33/33 SHA-256, 161 neg ctrls) ==="
TS="$(now_s)"
bash "${R8_DIR}/hunt_alg_povm/verify_all.sh"
T_HUNT="$(diff_s "${TS}")"
echo "  Stage [4/18] hunt_alg_povm/verify_all.sh done in ${T_HUNT}s"

echo "=== [5/18] W1 Track c2_sos exact verifier suite (16/16 SHA-256, 51 neg ctrls) ==="
TS="$(now_s)"
bash "${R8_DIR}/c2_sos/verify_all.sh"
T_C2SOS="$(diff_s "${TS}")"
echo "  Stage [5/18] c2_sos/verify_all.sh done in ${T_C2SOS}s"

echo "=== [6/18] W2 Track peres_deform exact verifier suite (10/10 SHA-256, 32 neg ctrls) ==="
TS="$(now_s)"
bash "${R8_DIR}/peres_deform/verify_all.sh"
T_PDEF="$(diff_s "${TS}")"
echo "  Stage [6/18] peres_deform/verify_all.sh done in ${T_PDEF}s"

echo "=== [7/18] W2 Track peres33_p7_exact exact verifier suite (9/9 SHA-256, 52 neg ctrls) ==="
TS="$(now_s)"
bash "${R8_DIR}/peres33_p7_exact/verify_all.sh"
T_P33="$(diff_s "${TS}")"
echo "  Stage [7/18] peres33_p7_exact/verify_all.sh done in ${T_P33}s"

echo "=== [8/18] W2 Track mubf6_exact exact verifier suite (17/17 SHA-256, 62 neg ctrls) ==="
TS="$(now_s)"
bash "${R8_DIR}/mubf6_exact/verify_all.sh"
T_MUBF6="$(diff_s "${TS}")"
echo "  Stage [8/18] mubf6_exact/verify_all.sh done in ${T_MUBF6}s"

echo "=== [9/18] W2 Track c2_sharp exact verifier suite (18/18 SHA-256, 57 neg ctrls) ==="
TS="$(now_s)"
bash "${R8_DIR}/c2_sharp/verify_all.sh"
T_C2SH="$(diff_s "${TS}")"
echo "  Stage [9/18] c2_sharp/verify_all.sh done in ${T_C2SH}s"

echo "=== [10/18] W1 Independent skeptic audit: synth_cont (zero shared imports, 10 CLI ctrls) ==="
TS="$(now_s)"
"${PY}" -B "${R8_DIR}/verify/audit_synth_cont.py"
T_ASYNTH="$(diff_s "${TS}")"
echo "  Stage [10/18] audit_synth_cont.py done in ${T_ASYNTH}s"

echo "=== [11/18] W1 Independent skeptic audit: m56_bounds (zero shared imports, 22 CLI ctrls) ==="
TS="$(now_s)"
"${PY}" -B "${R8_DIR}/verify/audit_m56_bounds.py"
T_AM56="$(diff_s "${TS}")"
echo "  Stage [11/18] audit_m56_bounds.py done in ${T_AM56}s"

echo "=== [12/18] W1 Independent skeptic audit: hunt_alg_povm (zero shared imports, 40 CLI ctrls) ==="
TS="$(now_s)"
"${PY}" -B "${R8_DIR}/verify/audit_hunt_alg_povm.py"
T_AHUNT="$(diff_s "${TS}")"
echo "  Stage [12/18] audit_hunt_alg_povm.py done in ${T_AHUNT}s"

echo "=== [13/18] W1 Independent skeptic audit: c2_sos (zero shared imports, 22 CLI ctrls) ==="
TS="$(now_s)"
"${PY}" -B "${R8_DIR}/verify/audit_c2_sos.py"
T_AC2SOS="$(diff_s "${TS}")"
echo "  Stage [13/18] audit_c2_sos.py done in ${T_AC2SOS}s"

echo "=== [14/18] W2 Independent skeptic audit: peres_deform (zero shared imports, 14 CLI ctrls) ==="
TS="$(now_s)"
"${PY}" -B "${R8_DIR}/verify/audit_peres_deform.py"
T_APDEF="$(diff_s "${TS}")"
echo "  Stage [14/18] audit_peres_deform.py done in ${T_APDEF}s"

echo "=== [15/18] W2 Independent skeptic audit: peres33_p7_exact (zero shared imports, 40 CLI ctrls) ==="
TS="$(now_s)"
"${PY}" -B "${R8_DIR}/verify/audit_peres33_p7_exact.py"
T_AP33="$(diff_s "${TS}")"
echo "  Stage [15/18] audit_peres33_p7_exact.py done in ${T_AP33}s"

echo "=== [16/18] W2 Independent skeptic audit: mubf6_exact (zero shared imports, 40 CLI ctrls) ==="
TS="$(now_s)"
"${PY}" -B "${R8_DIR}/verify/audit_mubf6_exact.py"
T_AMUBF6="$(diff_s "${TS}")"
echo "  Stage [16/18] audit_mubf6_exact.py done in ${T_AMUBF6}s"

echo "=== [17/18] W2 Independent skeptic audit: c2_sharp (zero shared imports, 48 extra ctrls) ==="
TS="$(now_s)"
"${PY}" -B "${R8_DIR}/verify/audit_c2_sharp.py"
T_AC2SH="$(diff_s "${TS}")"
echo "  Stage [17/18] audit_c2_sharp.py done in ${T_AC2SH}s"

echo "=== [18/18] Post-run Round 8 checksums (125/125 -> 573/573 total), frozen pins & tree hygiene ==="
TS="$(now_s)"
W1_TOT=0
for d in synth_cont m56_bounds hunt_alg_povm c2_sos; do
  n="$(wc -l < "${R8_DIR}/${d}/SHA256SUMS" | tr -d ' ')"
  (cd "${R8_DIR}/${d}" && shasum -a 256 -c SHA256SUMS >/dev/null)
  echo "  OK: round8/${d}/SHA256SUMS (${n}/${n})"
  W1_TOT=$((W1_TOT + n))
done
W2_TOT=0
for d in peres_deform peres33_p7_exact mubf6_exact c2_sharp; do
  n="$(wc -l < "${R8_DIR}/${d}/SHA256SUMS" | tr -d ' ')"
  (cd "${R8_DIR}/${d}" && shasum -a 256 -c SHA256SUMS >/dev/null)
  echo "  OK: round8/${d}/SHA256SUMS (${n}/${n})"
  W2_TOT=$((W2_TOT + n))
done
R8_TOT=$((W1_TOT + W2_TOT))
ALL_TOT=$((PRIOR_TOT + R8_TOT))
if [ "${W1_TOT}" -ne 71 ] || [ "${W2_TOT}" -ne 54 ] || [ "${R8_TOT}" -ne 125 ] || [ "${ALL_TOT}" -ne 573 ]; then
  echo "ERROR: expected 71 W1 + 54 W2 = 125 R8 / 573 total SHA-256 entries, got ${W1_TOT} + ${W2_TOT} = ${R8_TOT} / ${ALL_TOT}" >&2
  exit 1
fi
check_frozen_scalars

"${PY}" -B - "${R8_DIR}" <<'PYEOF'
import os, sys

r8 = sys.argv[1]
bad_names = {"__pycache__", ".DS_Store"}
bad_exts = (".pyc", ".pyo", ".so", ".dylib", ".tmp")
macho_magics = {
    b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe",
    b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe",
    b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca",
}
bad = []
macho = []
n_files = 0
for dirpath, dirnames, filenames in os.walk(r8):
    for dn in dirnames:
        if dn in bad_names:
            bad.append(os.path.join(dirpath, dn))
    for fn in filenames:
        p = os.path.join(dirpath, fn)
        n_files += 1
        if fn in bad_names or fn.endswith(bad_exts):
            bad.append(p)
        if os.path.isfile(p) and not os.path.islink(p):
            with open(p, "rb") as f:
                hdr = f.read(4)
            if hdr in macho_magics:
                macho.append(p)
assert not bad, f"Forbidden cache/binary/temp artifacts under round8/: {bad}"
assert not macho, f"Mach-O binaries found under round8/: {macho}"
print(f"  OK: clean tree hygiene under round8/ ({n_files} regular files checked, 0 stray/cache/Mach-O)")
PYEOF

T_HYG="$(diff_s "${TS}")"
echo "  Stage [18/18] done in ${T_HYG}s"

T_W1_AUTH="$(sum_s "${T_SYNTH}" "${T_M56}" "${T_HUNT}" "${T_C2SOS}")"
T_W2_AUTH="$(sum_s "${T_PDEF}" "${T_P33}" "${T_MUBF6}" "${T_C2SH}")"
T_AUTH_TOT="$(sum_s "${T_W1_AUTH}" "${T_W2_AUTH}")"
T_W1_AUD="$(sum_s "${T_ASYNTH}" "${T_AM56}" "${T_AHUNT}" "${T_AC2SOS}")"
T_W2_AUD="$(sum_s "${T_APDEF}" "${T_AP33}" "${T_AMUBF6}" "${T_AC2SH}")"
T_AUD_TOT="$(sum_s "${T_W1_AUD}" "${T_W2_AUD}")"
ELAPSED="$(diff_s "${T_START}")"

echo "=== STAGE TIMINGS ==="
echo "  Prior [1]:     ${T_PRIOR}s (448/448 SHA-256 + frozen pins)"
echo "  W1 suites:     synth_cont=${T_SYNTH}s m56_bounds=${T_M56}s hunt_alg_povm=${T_HUNT}s c2_sos=${T_C2SOS}s (subtotal=${T_W1_AUTH}s)"
echo "  W2 suites:     peres_deform=${T_PDEF}s peres33_p7_exact=${T_P33}s mubf6_exact=${T_MUBF6}s c2_sharp=${T_C2SH}s (subtotal=${T_W2_AUTH}s)"
echo "  Author total:  ${T_AUTH_TOT}s (8 tracks)"
echo "  W1 audits:     synth_cont=${T_ASYNTH}s m56_bounds=${T_AM56}s hunt_alg_povm=${T_AHUNT}s c2_sos=${T_AC2SOS}s (subtotal=${T_W1_AUD}s)"
echo "  W2 audits:     peres_deform=${T_APDEF}s peres33_p7_exact=${T_AP33}s mubf6_exact=${T_AMUBF6}s c2_sharp=${T_AC2SH}s (subtotal=${T_W2_AUD}s)"
echo "  Audit total:   ${T_AUD_TOT}s (8 zero-shared-import audits)"
echo "  Hygiene [18]:  ${T_HYG}s"
echo "=== ALL ROUND 8 EXACT VERIFIERS (8/8 TRACKS, 510/510 BUILT-IN NEG CTRLS, 36/36 FLAG GUARDS), INDEPENDENT AUDITS (236/236 EXTRA CTRLS; 746/746 TOTAL), HYGIENE, AND ${ALL_TOT}/573 SHA-256 CHECKSUMS PASSED (${ELAPSED}s) ==="
