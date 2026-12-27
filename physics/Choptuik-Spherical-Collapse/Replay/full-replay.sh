#!/usr/bin/env bash
# Run inside a tree created by prepare.py prepare.
# The numerical commands follow review/whole-reconstruction-audit/COMMANDS.md.
set -euo pipefail
fail() { printf '%s\n' "$*" >&2; exit 1; }
if [[ $# != 2 ]]; then fail 'Usage: bash full-replay.sh check|interval|recompute WORK_DIRECTORY'; fi
mode="$1"
case "$mode" in check|interval|recompute) ;; *) fail 'Choose check, interval or recompute.' ;; esac
root=$(cd "$2" && pwd -P)
[[ -f "$root/.checked" && "$(cat "$root/.checked")" = prepare ]] || fail 'First run prepare.py prepare in a new location.'
jobs="${JOBS:-4}"
[[ "$jobs" =~ ^[1-9][0-9]*$ && "$jobs" -le 64 ]] || fail 'Set JOBS between 1 and 64.'
p=$("${PYTHON:-python3}" -B -c 'import sys;print(sys.executable)')
g="${GMP_PREFIX:-}"
if [[ -z "$g" ]] && command -v brew >/dev/null; then g=$(brew --prefix gmp); fi
[[ -n "$g" && -f "$g/include/gmpxx.h" && -d "$g/lib" ]] || fail 'Set GMP_PREFIX to the GMP and GMPXX installation prefix.'
g=$(cd "$g" && pwd -P)
export GMP_PREFIX="$g" POSITIVE_GMP_PREFIX="$g"
zig="${ZIG:-}"
if [[ -z "$zig" ]]; then zig=$(command -v zig || true); fi
if [[ -z "$zig" ]]; then
  zig=$("$p" -B -c 'import importlib.util, pathlib; z=importlib.util.find_spec("ziglang"); print(pathlib.Path(z.origin).with_name("zig") if z and z.origin else "")')
fi
if [[ -n "$zig" ]]; then
  [[ -x "$zig" ]] || fail 'Set ZIG to the compiler executable.'
  zig=$(cd "$(dirname "$zig")" && pwd -P)/$(basename "$zig")
  echo "Secondary compiler $("$zig" version)"
fi
cd "$root/rebuild"
test -f controls/historical.cpp && test -f controls/fixed.cpp || fail "Missing signed-product control sources."
b=review/whole-reconstruction-audit
w=tmp/whole-audit-repeat
[[ ! -e "$w" ]] || fail 'Use a new prepared tree for each numerical run.'
"$p" -E -B - "$mode" "$g" "$zig" <<'PREFLIGHT'
from pathlib import Path
import json,platform,sys,subprocess,tempfile,struct,shutil
import flint,numpy,scipy,sympy,pytest
if not __debug__ or sys.byteorder != "little" or struct.calcsize("l")!=8 or sys.version_info < (3,11):
    raise SystemExit("Use unoptimized Python 3.11+ on a little-endian LP64 host.")
mode,g,zig=sys.argv[1:]
with tempfile.TemporaryDirectory() as td:
    binary=str(Path(td)/"check")
    probe=b'#include <gmpxx.h>\n#include <zlib.h>\nint main(){mpz_class n(1); return (n+n==2 && zlibVersion()) ? 0 : 1;}\n'
    subprocess.run(["clang++","-std=c++20","-fsanitize=undefined","-isystem",g+"/include",
                    "-L"+g+"/lib","-Wl,-rpath,"+g+"/lib","-x","c++","-","-lgmpxx","-lgmp","-lz","-o",binary],
                   input=probe,check=True)
    subprocess.run([binary],check=True)
print("Compiled and ran a C++20 probe with UBSan, zlib, GMP and GMPXX.")
receipt=json.loads(Path("review/interval-independent/receipt.json").read_text())
env=dict(platform=platform.platform(),python=platform.python_version(),numpy=numpy.__version__,
         python_flint=flint.__version__,flint=flint.__FLINT_VERSION__,extra_clang=bool(zig))
print("Active environment",env)
different=[k for k,v in env.items() if v!=receipt[k]]
for k in different:
    print("Reference requires",k,receipt[k])
if zig and subprocess.check_output([zig,"version"],text=True).strip()!="0.14.1":
    different.append("zig")
    print("Reference used Zig 0.14.1")
if different:
    print("Recorded version fields differ. Compare numerical results and inspect the new receipt.")
print("Free scratch space in GiB",shutil.disk_usage(".").free//2**30)
PREFLIGHT
if [[ "$mode" = check ]]; then echo "Preflight complete. No solvers started."; exit 0; fi
"$p" -E -B -S control-sources.py "$root"
mkdir "$w"
audit=("$p" -B "$root/interval-source/review/interval-independent/audit.py" --gmp "$g" --jobs "$jobs")
if [[ -n "$zig" ]]; then audit+=(--zig "$zig"); fi
"${audit[@]}" > "$w/primitives.log"
prim=$(head -1 "$w/primitives.log")
test -f "$prim/receipt.json"
echo "Fresh interval reports under $prim"
if [[ "$mode" = interval ]]; then
  echo "Compare its receipt.json with review/interval-independent/receipt.json."
  exit 0
fi
"$p" -E -B -S review/rt-independent/residual/proof.py --workers "$jobs"
"$p" -E -B review/rt-independent/geometry/verify_geometry.py
"$p" -E -B review/rt-reconstruction/rebuild.py --work "$w/rt" --jobs "$jobs" --oracle-jobs "$jobs"
"$p" -E -B -S review/rt-reconstruction/verify.py --results "$w/rt/results" --match
"$p" -E -B review/gain-reconstruction/rebuild.py --out "$w/gain" --jobs "$jobs"
"$p" -E -B review/trial-reconstruction/arbcheck/build.py --out "$w/arbcheck"
"$p" -E -B -S review/turn-reconstruction/rebuild.py --out "$w/turn" --gmp "$g" --jobs "$jobs" --compare
"$p" -E -B -S review/return-reconstruction/isolate.py --work "$w/return" --jobs "$jobs"
"$p" -E -B -S review/return-reconstruction/graph.py \
  --gain "$w/gain" --trial "$w/turn/trial" \
  --axis "$w/return/output/axis/certificate.json" --out "$w/graph.json"
cmp "$w/graph.json" review/return-reconstruction/graph.json

mkdir "$w/regen" "$w/oldcentral"
s=review/escape-independent/flow
"$p" -E -B -S "$s/shape_nodes.py" "$w/oldcentral" --workers "$jobs" --gmp "$g"
"$p" -E -B -S "$s/shape.py" "$w/oldcentral"
(
  abs="$PWD/$w/oldcentral"
  cd review/escape-independent
  "$p" -E -B -S ../chain-audit/rounding.py "$abs"
)
"$p" -E -B -S review/positive-reconstruction/nodes.py --out "$w/regen/products" --jobs "$jobs" --gmp "$g"
clang++ -std=c++20 -O3 -isystem "$g/include" "-L$g/lib" "-Wl,-rpath,$g/lib" \
  review/negative-independent/node_costs.cpp -lgmpxx -lgmp -o "$w/regen/node_costs"
"$p" -E -B -S review/negative-independent/make_nodes.py \
  "$w/regen/node_costs" "$w/regen/negative.ndjson" --jobs "$jobs" --raw tmp
"$p" -E -B -S "$b/late.py" positive --source "$w/regen" --turn "$w/turn" \
  --out "$w/positive" --jobs "$jobs" --gmp "$g"
"$p" -E -B -S "$b/late.py" negative --source "$w/regen" --out "$w/negative" --jobs "$jobs"

"$p" -E -B -S "$b/recheck.py" --work "$w" --out "$w/final" --jobs "$jobs"

# Recheck the current edition against the new output, from the unmodified verifier tree.
(
  absolute="$PWD/$w"
  cd "$root/rebuild"
  "$p" -I -B -S review/neon-2026-12-18/check_margins.py --self-test --work "$absolute"
  "$p" -I -B -S review/neon-2026-12-18/check_p15.py --work "$absolute"
)
echo "Recomputation and component checks completed. Inspect $w/final/checks.json."
echo "Compare $prim/receipt.json with review/interval-independent/receipt.json."
echo "The independent loader and local environment are recorded in the new results."
