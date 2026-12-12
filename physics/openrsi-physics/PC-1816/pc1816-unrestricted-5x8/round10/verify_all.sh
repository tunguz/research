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

R10_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "${R10_DIR}/.." && pwd)"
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
assert len(res_data) >= 69770, f"RESULTS.md shrunk to {len(res_data)} B (< 69770)"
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

print(f"  OK: RESULTS.md ({len(res_data)} B; [:69770]={res_r9_sha[:12]}... [:60774]={res_r8_sha[:12]}...)")
print(f"  OK: HANDOFF.md ({len(ho_data)} B; SHA-256 {ho_sha[:12]}...)")
print("  OK: nonmax/results/cegar_{B8,P4B11}_state.json (2/2)")
PYEOF
}

T_START="$(now_s)"
echo "=== PC-1816 Round 10 Unified Replay (Python: $("${PY}" -B --version)) ==="

echo "=== [1/14] Protected prior checksums (699/699 across 31 manifests) + verify manifest (7/7) + frozen pins ==="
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
  round9/pair_bound round9/proj13_skel round9/sum14 round9/verify
do
  n="$(wc -l < "${ROOT_DIR}/${d}/SHA256SUMS" | tr -d ' ')"
  (cd "${ROOT_DIR}/${d}" && shasum -a 256 -c SHA256SUMS >/dev/null)
  echo "  OK: ${d}/SHA256SUMS (${n}/${n})"
  PRIOR_TOT=$((PRIOR_TOT + n))
done
if [ "${PRIOR_TOT}" -ne 699 ]; then
  echo "ERROR: expected 699 prior SHA-256 entries, got ${PRIOR_TOT}" >&2
  exit 1
fi
V_N="$(wc -l < "${R10_DIR}/verify/SHA256SUMS" | tr -d ' ')"
(cd "${R10_DIR}/verify" && shasum -a 256 -c SHA256SUMS >/dev/null)
echo "  OK: round10/verify/SHA256SUMS (${V_N}/${V_N})"
if [ "${V_N}" -ne 7 ]; then
  echo "ERROR: expected 7 round10/verify SHA-256 entries, got ${V_N}" >&2
  exit 1
fi
check_frozen_scalars
T_PRIOR="$(diff_s "${TS}")"
echo "  Stage [1/14] done in ${T_PRIOR}s (${PRIOR_TOT}/699 prior + ${V_N}/7 verify SHA-256 + frozen pins OK)"

echo "=== [2/14] Author suite: family_4param (8/8 SHA-256, 30 built-in neg ctrls) ==="
TS="$(now_s)"
bash "${R10_DIR}/family_4param/verify_all.sh"
T_F4P="$(diff_s "${TS}")"
echo "  Stage [2/14] family_4param/verify_all.sh done in ${T_F4P}s"

echo "=== [3/14] Author suite: sibling_families (15/15 SHA-256, 41 built-in neg ctrls) ==="
TS="$(now_s)"
bash "${R10_DIR}/sibling_families/verify_all.sh"
T_SIB="$(diff_s "${TS}")"
echo "  Stage [3/14] sibling_families/verify_all.sh done in ${T_SIB}s"

echo "=== [4/14] Author suite: nonmax_dev56 (19/19 SHA-256, 38 built-in neg ctrls) ==="
TS="$(now_s)"
bash "${R10_DIR}/nonmax_dev56/verify_all.sh"
T_NM56="$(diff_s "${TS}")"
echo "  Stage [4/14] nonmax_dev56/verify_all.sh done in ${T_NM56}s"

echo "=== [5/14] Author suite: pattern_free (11/11 SHA-256, 36 built-in neg ctrls) ==="
TS="$(now_s)"
bash "${R10_DIR}/pattern_free/verify_all.sh"
T_PF="$(diff_s "${TS}")"
echo "  Stage [5/14] pattern_free/verify_all.sh done in ${T_PF}s"

echo "=== [6/14] Author suite: val_tails (12/12 SHA-256, 52 built-in neg ctrls + indep) ==="
TS="$(now_s)"
bash "${R10_DIR}/val_tails/verify_all.sh"
T_VAL="$(diff_s "${TS}")"
echo "  Stage [6/14] val_tails/verify_all.sh done in ${T_VAL}s"

echo "=== [7/14] Author suite: proj13_complete (113/113 SHA-256, 43 built-in neg ctrls) ==="
TS="$(now_s)"
bash "${R10_DIR}/proj13_complete/verify_all.sh"
T_PROJ="$(diff_s "${TS}")"
echo "  Stage [7/14] proj13_complete/verify_all.sh done in ${T_PROJ}s"

echo "=== [8/14] Independent skeptic audit: family_4param (zero shared imports, 14 CLI tampers) ==="
TS="$(now_s)"
"${PY}" -B "${R10_DIR}/verify/audit_family_4param.py"
T_AF4P="$(diff_s "${TS}")"
echo "  Stage [8/14] audit_family_4param.py done in ${T_AF4P}s"

echo "=== [9/14] Independent skeptic audit: sibling_families (zero shared imports, 16 CLI tampers) ==="
TS="$(now_s)"
"${PY}" -B "${R10_DIR}/verify/audit_sibling_families.py"
T_ASIB="$(diff_s "${TS}")"
echo "  Stage [9/14] audit_sibling_families.py done in ${T_ASIB}s"

echo "=== [10/14] Independent skeptic audit: nonmax_dev56 (zero shared imports, 16 CLI tampers) ==="
TS="$(now_s)"
"${PY}" -B "${R10_DIR}/verify/audit_nonmax_dev56.py"
T_ANM56="$(diff_s "${TS}")"
echo "  Stage [10/14] audit_nonmax_dev56.py done in ${T_ANM56}s"

echo "=== [11/14] Independent skeptic audit: pattern_free (zero shared imports, 16 CLI tampers) ==="
TS="$(now_s)"
"${PY}" -B "${R10_DIR}/verify/audit_pattern_free.py"
T_APF="$(diff_s "${TS}")"
echo "  Stage [11/14] audit_pattern_free.py done in ${T_APF}s"

echo "=== [12/14] Independent skeptic audit: val_tails (zero shared imports, 18 CLI tampers) ==="
TS="$(now_s)"
"${PY}" -B "${R10_DIR}/verify/audit_val_tails.py"
T_AVAL="$(diff_s "${TS}")"
echo "  Stage [12/14] audit_val_tails.py done in ${T_AVAL}s"

echo "=== [13/14] Independent skeptic audit: proj13_complete (zero shared imports, 14 CLI tampers) ==="
TS="$(now_s)"
"${PY}" -B "${R10_DIR}/verify/audit_proj13_complete.py"
T_APROJ="$(diff_s "${TS}")"
echo "  Stage [13/14] audit_proj13_complete.py done in ${T_APROJ}s"

echo "=== [14/14] Post-run Round 10 checksums (178 author + 7 verify = 185 -> 884/884 total), frozen pins & tree hygiene ==="
TS="$(now_s)"
R10_AUTH=0
for d in family_4param sibling_families nonmax_dev56 pattern_free val_tails proj13_complete; do
  n="$(wc -l < "${R10_DIR}/${d}/SHA256SUMS" | tr -d ' ')"
  (cd "${R10_DIR}/${d}" && shasum -a 256 -c SHA256SUMS >/dev/null)
  echo "  OK: round10/${d}/SHA256SUMS (${n}/${n})"
  R10_AUTH=$((R10_AUTH + n))
done
(cd "${R10_DIR}/verify" && shasum -a 256 -c SHA256SUMS >/dev/null)
echo "  OK: round10/verify/SHA256SUMS (${V_N}/${V_N})"
R10_TOT=$((R10_AUTH + V_N))
ALL_TOT=$((PRIOR_TOT + R10_TOT))
if [ "${R10_AUTH}" -ne 178 ] || [ "${R10_TOT}" -ne 185 ] || [ "${ALL_TOT}" -ne 884 ]; then
  echo "ERROR: expected 178 author + 7 verify = 185 R10 / 884 total SHA-256 entries, got ${R10_AUTH} + ${V_N} = ${R10_TOT} / ${ALL_TOT}" >&2
  exit 1
fi
check_frozen_scalars

"${PY}" -B - "${R10_DIR}" <<'PYEOF'
import os, sys

r10 = sys.argv[1]
bad_names = {"__pycache__", ".DS_Store"}
bad_exts = (".pyc", ".pyo", ".so", ".dylib", ".tmp")
bin_magics = {
    b"\xfe\xed\xfa\xce", b"\xce\xfa\xed\xfe",
    b"\xfe\xed\xfa\xcf", b"\xcf\xfa\xed\xfe",
    b"\xca\xfe\xba\xbe", b"\xbe\xba\xfe\xca",
    b"\x7fELF",
}
bad = []
n_files = 0
for dirpath, dirnames, filenames in os.walk(r10):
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
print(f"  OK: clean tree hygiene under round10/ ({n_files} regular files checked, BAD_COUNT={len(bad)})")
assert not bad, f"Forbidden cache/binary/temp artifacts under round10/: {bad}"
PYEOF

T_HYG="$(diff_s "${TS}")"
echo "  Stage [14/14] done in ${T_HYG}s"

T_AUTH_TOT="$(sum_s "${T_F4P}" "${T_SIB}" "${T_NM56}" "${T_PF}" "${T_VAL}" "${T_PROJ}")"
T_AUD_TOT="$(sum_s "${T_AF4P}" "${T_ASIB}" "${T_ANM56}" "${T_APF}" "${T_AVAL}" "${T_APROJ}")"
ELAPSED="$(diff_s "${T_START}")"

echo "=== STAGE TIMINGS ==="
echo "  Prior [1]:     ${T_PRIOR}s (699/699 prior + 7/7 verify SHA-256 + frozen pins)"
echo "  Author [2-7]:  family_4param=${T_F4P}s sibling_families=${T_SIB}s nonmax_dev56=${T_NM56}s pattern_free=${T_PF}s val_tails=${T_VAL}s proj13_complete=${T_PROJ}s (subtotal=${T_AUTH_TOT}s)"
echo "  Audit [8-13]:  family_4param=${T_AF4P}s sibling_families=${T_ASIB}s nonmax_dev56=${T_ANM56}s pattern_free=${T_APF}s val_tails=${T_AVAL}s proj13_complete=${T_APROJ}s (subtotal=${T_AUD_TOT}s)"
echo "  Hygiene [14]:  ${T_HYG}s"
echo "=== ALL ROUND 10 EXACT VERIFIERS (6/6 TRACKS, 240/240 BUILT-IN NEG CTRLS), INDEPENDENT AUDITS (94/94 CLI TAMPERS; 334/334 TOTAL), HYGIENE (BAD_COUNT=0), AND ${ALL_TOT}/884 SHA-256 CHECKSUMS PASSED (${ELAPSED}s) ==="
