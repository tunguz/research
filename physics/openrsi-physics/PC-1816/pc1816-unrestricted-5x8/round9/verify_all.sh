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

R9_DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT_DIR="$(cd "${R9_DIR}/.." && pwd)"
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
assert len(res_data) >= 60774, f"RESULTS.md shrunk to {len(res_data)} B (< 60774)"
res_pfx_sha = sha_bytes(res_data[:60774])
exp_res_sha = "35cf2f10656ca41b57d53733c564a90ef1683fe3832550cb90c9a35e0ba153dc"
assert res_pfx_sha == exp_res_sha, f"RESULTS.md[:60774] mismatch: {res_pfx_sha}"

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

print(f"  OK: RESULTS.md ({len(res_data)} B; [:60774] SHA-256 {res_pfx_sha[:12]}...)")
print(f"  OK: HANDOFF.md ({len(ho_data)} B; SHA-256 {ho_sha[:12]}...)")
print("  OK: nonmax/results/cegar_{B8,P4B11}_state.json (2/2)")
PYEOF
}

T_START="$(now_s)"
echo "=== PC-1816 Round 9 Unified Replay (Python: $("${PY}" -B --version)) ==="

echo "=== [1/14] Protected prior checksums (573/573 across 24 manifests) + verify manifest (7/7) + frozen pins ==="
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
  round8/peres_deform round8/peres33_p7_exact round8/mubf6_exact round8/c2_sharp
do
  n="$(wc -l < "${ROOT_DIR}/${d}/SHA256SUMS" | tr -d ' ')"
  (cd "${ROOT_DIR}/${d}" && shasum -a 256 -c SHA256SUMS >/dev/null)
  echo "  OK: ${d}/SHA256SUMS (${n}/${n})"
  PRIOR_TOT=$((PRIOR_TOT + n))
done
if [ "${PRIOR_TOT}" -ne 573 ]; then
  echo "ERROR: expected 573 prior SHA-256 entries, got ${PRIOR_TOT}" >&2
  exit 1
fi
V_N="$(wc -l < "${R9_DIR}/verify/SHA256SUMS" | tr -d ' ')"
(cd "${R9_DIR}/verify" && shasum -a 256 -c SHA256SUMS >/dev/null)
echo "  OK: round9/verify/SHA256SUMS (${V_N}/${V_N})"
if [ "${V_N}" -ne 7 ]; then
  echo "ERROR: expected 7 round9/verify SHA-256 entries, got ${V_N}" >&2
  exit 1
fi
check_frozen_scalars
T_PRIOR="$(diff_s "${TS}")"
echo "  Stage [1/14] done in ${T_PRIOR}s (${PRIOR_TOT}/573 prior + ${V_N}/7 verify SHA-256 + frozen pins OK)"

echo "=== [2/14] Author suite: deform_strata (13/13 SHA-256, 30 built-in neg ctrls) ==="
TS="$(now_s)"
bash "${R9_DIR}/deform_strata/verify_all.sh"
T_DEF="$(diff_s "${TS}")"
echo "  Stage [2/14] deform_strata/verify_all.sh done in ${T_DEF}s"

echo "=== [3/14] Author suite: proj13_skel (47/47 SHA-256, 47 built-in neg ctrls) ==="
TS="$(now_s)"
bash "${R9_DIR}/proj13_skel/verify_all.sh"
T_PROJ="$(diff_s "${TS}")"
echo "  Stage [3/14] proj13_skel/verify_all.sh done in ${T_PROJ}s"

echo "=== [4/14] Author suite: pair_bound (14/14 SHA-256, 30 built-in neg ctrls) ==="
TS="$(now_s)"
bash "${R9_DIR}/pair_bound/verify_all.sh"
T_PAIR="$(diff_s "${TS}")"
echo "  Stage [4/14] pair_bound/verify_all.sh done in ${T_PAIR}s"

echo "=== [5/14] Author suite: sum14 (14/14 SHA-256, 32 built-in neg ctrls) ==="
TS="$(now_s)"
bash "${R9_DIR}/sum14/verify_all.sh"
T_SUM14="$(diff_s "${TS}")"
echo "  Stage [5/14] sum14/verify_all.sh done in ${T_SUM14}s"

echo "=== [6/14] Author suite: nonmax_lattice (18/18 SHA-256, 36 built-in neg ctrls) ==="
TS="$(now_s)"
bash "${R9_DIR}/nonmax_lattice/verify_all.sh"
T_NONMAX="$(diff_s "${TS}")"
echo "  Stage [6/14] nonmax_lattice/verify_all.sh done in ${T_NONMAX}s"

echo "=== [7/14] Author suite: exceptional (13/13 SHA-256, 32 built-in neg ctrls + indep) ==="
TS="$(now_s)"
bash "${R9_DIR}/exceptional/verify_all.sh"
T_EXC="$(diff_s "${TS}")"
echo "  Stage [7/14] exceptional/verify_all.sh done in ${T_EXC}s"

echo "=== [8/14] Independent skeptic audit: deform_strata (zero shared imports, 16 CLI tampers) ==="
TS="$(now_s)"
"${PY}" -B "${R9_DIR}/verify/audit_deform_strata.py"
T_ADEF="$(diff_s "${TS}")"
echo "  Stage [8/14] audit_deform_strata.py done in ${T_ADEF}s"

echo "=== [9/14] Independent skeptic audit: proj13_skel (zero shared imports, 14 CLI tampers) ==="
TS="$(now_s)"
"${PY}" -B "${R9_DIR}/verify/audit_proj13_skel.py"
T_APROJ="$(diff_s "${TS}")"
echo "  Stage [9/14] audit_proj13_skel.py done in ${T_APROJ}s"

echo "=== [10/14] Independent skeptic audit: pair_bound (zero shared imports, 12 CLI tampers) ==="
TS="$(now_s)"
"${PY}" -B "${R9_DIR}/verify/audit_pair_bound.py"
T_APAIR="$(diff_s "${TS}")"
echo "  Stage [10/14] audit_pair_bound.py done in ${T_APAIR}s"

echo "=== [11/14] Independent skeptic audit: sum14 (zero shared imports, 14 CLI tampers) ==="
TS="$(now_s)"
"${PY}" -B "${R9_DIR}/verify/audit_sum14.py"
T_ASUM14="$(diff_s "${TS}")"
echo "  Stage [11/14] audit_sum14.py done in ${T_ASUM14}s"

echo "=== [12/14] Independent skeptic audit: nonmax_lattice (zero shared imports, 14 CLI tampers) ==="
TS="$(now_s)"
"${PY}" -B "${R9_DIR}/verify/audit_nonmax_lattice.py"
T_ANONMAX="$(diff_s "${TS}")"
echo "  Stage [12/14] audit_nonmax_lattice.py done in ${T_ANONMAX}s"

echo "=== [13/14] Independent skeptic audit: exceptional (zero shared imports, 20 CLI tampers) ==="
TS="$(now_s)"
"${PY}" -B "${R9_DIR}/verify/audit_exceptional.py"
T_AEXC="$(diff_s "${TS}")"
echo "  Stage [13/14] audit_exceptional.py done in ${T_AEXC}s"

echo "=== [14/14] Post-run Round 9 checksums (119 author + 7 verify = 126 -> 699/699 total), frozen pins & tree hygiene ==="
TS="$(now_s)"
R9_AUTH=0
for d in deform_strata proj13_skel pair_bound sum14 nonmax_lattice exceptional; do
  n="$(wc -l < "${R9_DIR}/${d}/SHA256SUMS" | tr -d ' ')"
  (cd "${R9_DIR}/${d}" && shasum -a 256 -c SHA256SUMS >/dev/null)
  echo "  OK: round9/${d}/SHA256SUMS (${n}/${n})"
  R9_AUTH=$((R9_AUTH + n))
done
(cd "${R9_DIR}/verify" && shasum -a 256 -c SHA256SUMS >/dev/null)
echo "  OK: round9/verify/SHA256SUMS (${V_N}/${V_N})"
R9_TOT=$((R9_AUTH + V_N))
ALL_TOT=$((PRIOR_TOT + R9_TOT))
if [ "${R9_AUTH}" -ne 119 ] || [ "${R9_TOT}" -ne 126 ] || [ "${ALL_TOT}" -ne 699 ]; then
  echo "ERROR: expected 119 author + 7 verify = 126 R9 / 699 total SHA-256 entries, got ${R9_AUTH} + ${V_N} = ${R9_TOT} / ${ALL_TOT}" >&2
  exit 1
fi
check_frozen_scalars

"${PY}" -B - "${R9_DIR}" <<'PYEOF'
import os, sys

r9 = sys.argv[1]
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
for dirpath, dirnames, filenames in os.walk(r9):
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
print(f"  OK: clean tree hygiene under round9/ ({n_files} regular files checked, BAD_COUNT={len(bad)})")
assert not bad, f"Forbidden cache/binary/temp artifacts under round9/: {bad}"
PYEOF

T_HYG="$(diff_s "${TS}")"
echo "  Stage [14/14] done in ${T_HYG}s"

T_AUTH_TOT="$(sum_s "${T_DEF}" "${T_PROJ}" "${T_PAIR}" "${T_SUM14}" "${T_NONMAX}" "${T_EXC}")"
T_AUD_TOT="$(sum_s "${T_ADEF}" "${T_APROJ}" "${T_APAIR}" "${T_ASUM14}" "${T_ANONMAX}" "${T_AEXC}")"
ELAPSED="$(diff_s "${T_START}")"

echo "=== STAGE TIMINGS ==="
echo "  Prior [1]:     ${T_PRIOR}s (573/573 prior + 7/7 verify SHA-256 + frozen pins)"
echo "  Author [2-7]:  deform_strata=${T_DEF}s proj13_skel=${T_PROJ}s pair_bound=${T_PAIR}s sum14=${T_SUM14}s nonmax_lattice=${T_NONMAX}s exceptional=${T_EXC}s (subtotal=${T_AUTH_TOT}s)"
echo "  Audit [8-13]:  deform_strata=${T_ADEF}s proj13_skel=${T_APROJ}s pair_bound=${T_APAIR}s sum14=${T_ASUM14}s nonmax_lattice=${T_ANONMAX}s exceptional=${T_AEXC}s (subtotal=${T_AUD_TOT}s)"
echo "  Hygiene [14]:  ${T_HYG}s"
echo "=== ALL ROUND 9 EXACT VERIFIERS (6/6 TRACKS, 207/207 BUILT-IN NEG CTRLS), INDEPENDENT AUDITS (90/90 CLI TAMPERS; 297/297 TOTAL), HYGIENE (BAD_COUNT=0), AND ${ALL_TOT}/699 SHA-256 CHECKSUMS PASSED (${ELAPSED}s) ==="
