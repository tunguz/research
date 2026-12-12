#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1
export PATH="/usr/bin:/bin:/usr/sbin:/sbin:${PATH}"
export OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1
export VECLIB_MAXIMUM_THREADS=1
export MKL_NUM_THREADS=1

PY="/usr/bin/python3"
if [ ! -x "${PY}" ]; then
  echo "ERROR: stock ${PY} not found" >&2
  exit 1
fi

R11_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "${R11_DIR}/.." && pwd)"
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
assert len(res_data) >= 80910, f"RESULTS.md shrunk to {len(res_data)} B (< 80910)"
res_r10_sha = sha_bytes(res_data[:80910])
exp_r10_sha = "0b136384d42f05ec5e49d21f112daac3b7adfd1a777554f456c044800eb99151"
assert res_r10_sha == exp_r10_sha, f"RESULTS.md[:80910] mismatch: {res_r10_sha}"
res_r9_sha = sha_bytes(res_data[:69770])
exp_r9_sha = "b54b2a357a82cd4d96f2151fcd962f785d873c2dbc2b5ebe7660c50f8f20b92e"
assert res_r9_sha == exp_r9_sha, f"RESULTS.md[:69770] mismatch: {res_r9_sha}"
res_r8_sha = sha_bytes(res_data[:60774])
exp_r8_sha = "35cf2f10656ca41b57d53733c564a90ef1683fe3832550cb90c9a35e0ba153dc"
assert res_r8_sha == exp_r8_sha, f"RESULTS.md[:60774] mismatch: {res_r8_sha}"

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

print(f"  OK: RESULTS.md ({len(res_data)} B; [:80910]={res_r10_sha[:12]}... [:69770]={res_r9_sha[:12]}... [:60774]={res_r8_sha[:12]}...)")
print(f"  OK: HANDOFF.md ({len(ho_data)} B; SHA-256 {ho_sha[:12]}...)")
print("  OK: nonmax/results/cegar_{B8,P4B11}_state.json (2/2)")
PYEOF
}

T_START="$(now_s)"
echo "=== PC-1816 Round 11 Unified Replay (Python: $("${PY}" -B --version)) ==="

echo "=== [1/14] Protected prior checksums (884/884 across 38 manifests) + verify manifest (7/7) + frozen pins ==="
TS="$(now_s)"
PRIOR_TOT=0
for d in \
  followup \
  round3 \
  round4/proj13 round4/lib8to11 round4/rigidity4 \
  round5/proj13 round5/lib8to11 round5/rigidity4 \
  round6/proj13 round6/lib8to11 round6/rigidity4 round6/rigidity_c2 \
  round7/real2 round7/hybrids round7/fourier7 round7/t5_step6 \
  round8/synth_cont round8/m56_bounds round8/hunt_alg_povm round8/c2_sos \
  round8/peres_deform round8/peres33_p7_exact round8/mubf6_exact round8/c2_sharp \
  round9/deform_strata round9/exceptional round9/nonmax_lattice \
  round9/pair_bound round9/proj13_skel round9/sum14 round9/verify \
  round10/family_4param round10/sibling_families round10/nonmax_dev56 \
  round10/pattern_free round10/val_tails round10/proj13_complete round10/verify
do
  n="$(wc -l < "${ROOT_DIR}/${d}/SHA256SUMS" | tr -d ' ')"
  (cd "${ROOT_DIR}/${d}" && shasum -a 256 -c SHA256SUMS >/dev/null)
  echo "  OK: ${d}/SHA256SUMS (${n}/${n})"
  PRIOR_TOT=$((PRIOR_TOT + n))
done
if [ "${PRIOR_TOT}" -ne 884 ]; then
  echo "ERROR: expected 884 prior SHA-256 entries, got ${PRIOR_TOT}" >&2
  exit 1
fi
V_N="$(wc -l < "${R11_DIR}/verify/SHA256SUMS" | tr -d ' ')"
(cd "${R11_DIR}/verify" && shasum -a 256 -c SHA256SUMS >/dev/null)
echo "  OK: round11/verify/SHA256SUMS (${V_N}/${V_N})"
if [ "${V_N}" -ne 7 ]; then
  echo "ERROR: expected 7 round11/verify SHA-256 entries, got ${V_N}" >&2
  exit 1
fi
check_frozen_scalars
T_PRIOR="$(diff_s "${TS}")"
echo "  Stage [1/14] done in ${T_PRIOR}s (${PRIOR_TOT}/884 prior + ${V_N}/7 verify SHA-256 + frozen pins OK)"

echo "=== [2/14] Author suite: lit_and_paper (9/9 SHA-256, 34 built-in neg ctrls) ==="
TS="$(now_s)"
(cd "${R11_DIR}/lit_and_paper" && bash verify_all.sh)
T_LIT="$(diff_s "${TS}")"
echo "  Stage [2/14] lit_and_paper/verify_all.sh done in ${T_LIT}s"

echo "=== [3/14] Author suite: two_axis_m4 (7/7 SHA-256, 43 built-in neg ctrls) ==="
TS="$(now_s)"
(cd "${R11_DIR}/two_axis_m4" && bash verify_all.sh)
T_M4="$(diff_s "${TS}")"
echo "  Stage [3/14] two_axis_m4/verify_all.sh done in ${T_M4}s"

echo "=== [4/14] Author suite: proj13_pilot (69/69 SHA-256, 42 built-in neg ctrls) ==="
TS="$(now_s)"
(cd "${R11_DIR}/proj13_pilot" && bash verify_all.sh)
T_P13="$(diff_s "${TS}")"
echo "  Stage [4/14] proj13_pilot/verify_all.sh done in ${T_P13}s"

echo "=== [5/14] Author suite: clique_margin (11/11 SHA-256, 32 built-in neg ctrls) ==="
TS="$(now_s)"
(cd "${R11_DIR}/clique_margin" && bash verify_all.sh)
T_CM="$(diff_s "${TS}")"
echo "  Stage [5/14] clique_margin/verify_all.sh done in ${T_CM}s"

echo "=== [6/14] Author suite: family_allstate (10/10 SHA-256, 36 built-in neg ctrls) ==="
TS="$(now_s)"
(cd "${R11_DIR}/family_allstate" && bash verify_all.sh)
T_FA="$(diff_s "${TS}")"
echo "  Stage [6/14] family_allstate/verify_all.sh done in ${T_FA}s"

echo "=== [7/14] Author suite: order5_m6 (11/11 SHA-256, 39 built-in neg ctrls) ==="
TS="$(now_s)"
(cd "${R11_DIR}/order5_m6" && bash verify_all.sh)
T_O5="$(diff_s "${TS}")"
echo "  Stage [7/14] order5_m6/verify_all.sh done in ${T_O5}s"

echo "=== [8/14] Independent skeptic audit: lit_and_paper (zero shared imports, 14 CLI ctrls) ==="
TS="$(now_s)"
"${PY}" -B "${R11_DIR}/verify/audit_lit_and_paper.py"
T_ALIT="$(diff_s "${TS}")"
echo "  Stage [8/14] audit_lit_and_paper.py done in ${T_ALIT}s"

echo "=== [9/14] Independent skeptic audit: two_axis_m4 (zero shared imports, 11 CLI ctrls) ==="
TS="$(now_s)"
"${PY}" -B "${R11_DIR}/verify/audit_two_axis_m4.py"
T_AM4="$(diff_s "${TS}")"
echo "  Stage [9/14] audit_two_axis_m4.py done in ${T_AM4}s"

echo "=== [10/14] Independent skeptic audit: proj13_pilot (zero shared imports, 11 CLI ctrls) ==="
TS="$(now_s)"
"${PY}" -B "${R11_DIR}/verify/audit_proj13_pilot.py"
T_AP13="$(diff_s "${TS}")"
echo "  Stage [10/14] audit_proj13_pilot.py done in ${T_AP13}s"

echo "=== [11/14] Independent skeptic audit: clique_margin (zero shared imports, 12 CLI ctrls) ==="
TS="$(now_s)"
"${PY}" -B "${R11_DIR}/verify/audit_clique_margin.py"
T_ACM="$(diff_s "${TS}")"
echo "  Stage [11/14] audit_clique_margin.py done in ${T_ACM}s"

echo "=== [12/14] Independent skeptic audit: family_allstate (zero shared imports, 10 CLI ctrls) ==="
TS="$(now_s)"
"${PY}" -B "${R11_DIR}/verify/audit_family_allstate.py"
T_AFA="$(diff_s "${TS}")"
echo "  Stage [12/14] audit_family_allstate.py done in ${T_AFA}s"

echo "=== [13/14] Independent skeptic audit: order5_m6 (zero shared imports, 10 CLI ctrls) ==="
TS="$(now_s)"
"${PY}" -B "${R11_DIR}/verify/audit_order5_m6.py"
T_AO5="$(diff_s "${TS}")"
echo "  Stage [13/14] audit_order5_m6.py done in ${T_AO5}s"

echo "=== [14/14] Post-run Round 11 checksums (117 author + 7 verify = 124 -> 1,008/1,008 total), frozen pins & tree hygiene ==="
TS="$(now_s)"
R11_AUTH=0
for d in lit_and_paper two_axis_m4 proj13_pilot clique_margin family_allstate order5_m6; do
  n="$(wc -l < "${R11_DIR}/${d}/SHA256SUMS" | tr -d ' ')"
  (cd "${R11_DIR}/${d}" && shasum -a 256 -c SHA256SUMS >/dev/null)
  echo "  OK: round11/${d}/SHA256SUMS (${n}/${n})"
  R11_AUTH=$((R11_AUTH + n))
done
(cd "${R11_DIR}/verify" && shasum -a 256 -c SHA256SUMS >/dev/null)
echo "  OK: round11/verify/SHA256SUMS (${V_N}/${V_N})"
R11_TOT=$((R11_AUTH + V_N))
ALL_TOT=$((PRIOR_TOT + R11_TOT))
if [ "${R11_AUTH}" -ne 117 ] || [ "${R11_TOT}" -ne 124 ] || [ "${ALL_TOT}" -ne 1008 ]; then
  echo "ERROR: expected 117 author + 7 verify = 124 R11 / 1008 total SHA-256 entries, got ${R11_AUTH} + ${V_N} = ${R11_TOT} / ${ALL_TOT}" >&2
  exit 1
fi
check_frozen_scalars

"${PY}" -B - "${R11_DIR}" <<'PYEOF'
import os, sys

r11 = sys.argv[1]
bad_names = {"__pycache__", ".DS_Store"}
bad_exts = (".pyc", ".pyo", ".so", ".dylib", ".tmp", ".bak")
bin_magics = {
    b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe",
    b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe",
    b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca",
    b"\x7fELF",
}
bad = []
n_files = 0
for dirpath, dirnames, filenames in os.walk(r11):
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
            if hdr in bin_magics:
                bad.append(p)
print(f"  OK: clean tree hygiene under round11/ ({n_files} regular files checked, BAD_COUNT={len(bad)})")
assert not bad, f"Forbidden cache/binary/temp artifacts under round11/: {bad}"
PYEOF

T_HYG="$(diff_s "${TS}")"
echo "  Stage [14/14] done in ${T_HYG}s"

T_AUTH_TOT="$(sum_s "${T_LIT}" "${T_M4}" "${T_P13}" "${T_CM}" "${T_FA}" "${T_O5}")"
T_AUD_TOT="$(sum_s "${T_ALIT}" "${T_AM4}" "${T_AP13}" "${T_ACM}" "${T_AFA}" "${T_AO5}")"
ELAPSED="$(diff_s "${T_START}")"

echo "=== STAGE TIMINGS ==="
echo "  Prior [1]:     ${T_PRIOR}s (884/884 prior + 7/7 verify SHA-256 + frozen pins)"
echo "  Author [2-7]:  lit_and_paper=${T_LIT}s two_axis_m4=${T_M4}s proj13_pilot=${T_P13}s clique_margin=${T_CM}s family_allstate=${T_FA}s order5_m6=${T_O5}s (subtotal=${T_AUTH_TOT}s)"
echo "  Audit [8-13]:  lit_and_paper=${T_ALIT}s two_axis_m4=${T_AM4}s proj13_pilot=${T_AP13}s clique_margin=${T_ACM}s family_allstate=${T_AFA}s order5_m6=${T_AO5}s (subtotal=${T_AUD_TOT}s)"
echo "  Hygiene [14]:  ${T_HYG}s"
echo "=== ALL ROUND 11 EXACT VERIFIERS (6/6 TRACKS, 226/226 BUILT-IN NEG CTRLS), INDEPENDENT AUDITS (68/68 CLI TAMPERS; 294/294 + 18/18 GUARDS), HYGIENE (BAD_COUNT=0), AND ${ALL_TOT}/1008 SHA-256 CHECKSUMS PASSED (${ELAPSED}s) ==="
