# Reproducing the whole-proof audit

Run from the repository root. These instructions are for the expanded working tree of 18 December 2026. An unmodified copy of the illustrated release lacks the new sources. Check that the directories named in [the review](README.md) are present, including the earlier independent packages. The reference system used Python 3.12, NumPy, SciPy, SymPy, pytest, python-flint 0.9.0 with FLINT 3.6.0, GMP and GMPXX, Apple Clang with C++20 and a second Clang via Zig. The primitive receipt includes platform and library versions. See [its instructions](../interval-independent/README.md) if comparing from another host. The code expects a little-endian host with the stated rounding behavior.

The full run needs the raw RT tables, three profile files, periodic proposal, the release proposal directories under tmp, and the supporting files inventoried by the component checks. Keep the original relative paths. Allow at least 65 GiB of scratch space and consult the [RT memory guidance](../rt-reconstruction/README.md#reproduction). Decrease job counts on a smaller host. No command needs to alter the released code or the published receipts.

## Short checks

~~~sh
p="$PWD/.venv/bin/python"
b=review/whole-reconstruction-audit
"$p" -E -B -S "$b/joins.py"
"$p" -E -B -S "$b/test_joins.py" -v
"$p" -E -B -S paper/four_stage_review/bundle.py --verify-inputs
"$p" -E -B -S review/chain-audit/replay.py
~~~

The first command reads saved records only. The second injects logical failures after decoding. The last command checks the earlier independent interfaces. Its message about a fresh central coefficient file is addressed separately below. If the local source archive and four predecessor ZIPs are available, run the following as well. The second command needs the previous complete five-package run.

~~~sh
"$p" -E -B -S review/chain-audit/witnesses.py
"$p" -E -B -S review/chain-audit/replay.py --collect tmp/chain-audit
~~~

## Fresh numerical work

The order below permits a clean audit without the previous development directories. The original audit ran independent tasks concurrently, restarted the late solvers from pinned integer streams and then regenerated those streams separately. The following order regenerates the streams first. Use a new work directory on each run.

~~~sh
set -eu
p="$PWD/.venv/bin/python"
b=review/whole-reconstruction-audit
w=tmp/whole-audit-repeat
mkdir "$w"
g=$(cd ../h3-ffmpeg && pwd)
export GMP_PREFIX="$g" POSITIVE_GMP_PREFIX="$g"
zig=tmp/interval-independent/toolchain/local/ziglang/zig
"$p" -B review/interval-independent/audit.py --gmp "$g" --zig "$zig" --compare > "$w/primitives.log"
prim=$(head -1 "$w/primitives.log")
test -f "$prim/receipt.json"
"$p" -E -B -S review/rt-independent/residual/proof.py --workers 6
"$p" -E -B review/rt-independent/geometry/verify_geometry.py
"$p" -E -B review/rt-reconstruction/rebuild.py --work "$w/rt" --jobs 18 --oracle-jobs 18
"$p" -E -B -S review/rt-reconstruction/verify.py --results "$w/rt/results" --match
"$p" -E -B review/gain-reconstruction/rebuild.py --out "$w/gain" --jobs 24
"$p" -E -B review/trial-reconstruction/arbcheck/build.py --out "$w/arbcheck"
"$p" -E -B -S review/turn-reconstruction/rebuild.py --out "$w/turn" --gmp "$g" --jobs 14 --compare
"$p" -E -B -S review/return-reconstruction/isolate.py --work "$w/return" --jobs 12
"$p" -E -B -S review/return-reconstruction/graph.py \
  --gain "$w/gain" --trial "$w/turn/trial" \
  --axis "$w/return/output/axis/certificate.json" --out "$w/graph.json"
cmp "$w/graph.json" review/return-reconstruction/graph.json
~~~

The paths for GMP and Zig are machine-specific. Change them to the local installations if needed. The gain command includes the full spectral calculation from the table. The one-turn command includes the trial chart, the older independent transport and the separate early polynomial proof. The isolated return uses a minimal input tree. Its optional graph test follows the full spectral construction.

~~~sh
mkdir "$w/regen" "$w/oldcentral"
s=review/escape-independent/flow
"$p" -E -B -S "$s/shape_nodes.py" "$w/oldcentral" --workers 6 --gmp "$g"
"$p" -E -B -S "$s/shape.py" "$w/oldcentral"
(
  abs="$PWD/$w/oldcentral"
  cd review/escape-independent
  "$p" -E -B -S ../chain-audit/rounding.py "$abs"
)
"$p" -E -B -S review/positive-reconstruction/nodes.py --out "$w/regen/products" --jobs 23 --gmp "$g"
clang++ -std=c++20 -O3 -isystem "$g/include" "-L$g/lib" "-Wl,-rpath,$g/lib" \
  review/negative-independent/node_costs.cpp -lgmpxx -lgmp -o "$w/regen/node_costs"
"$p" -E -B -S review/negative-independent/make_nodes.py \
  "$w/regen/node_costs" "$w/regen/negative.ndjson" --jobs 14 --raw tmp
"$p" -E -B -S "$b/late.py" positive --source "$w/regen" --turn "$w/turn" \
  --out "$w/positive" --jobs 14 --gmp "$g"
"$p" -E -B -S "$b/late.py" negative --source "$w/regen" --out "$w/negative" --jobs 10
~~~

The older central replay is a diagnostic comparison. Clang warns about a missing return in the negative driver when its code is included under a renamed entry point by the positive producer. That renamed driver is never called. Do not call it as an ordinary function without giving it an explicit return.

## Final checks and receipt

~~~sh
"$p" -E -B -S "$b/recheck.py" --work "$w" --out "$w/final" --jobs 5
"$p" -E -B -S "$b/joins.py" --work "$w" --primitives "$prim" --out "$w/certificate.json"
cmp "$b/certificate.json" "$w/certificate.json"
~~~

The driver saves commands, log digests and exit codes in the work tree. In the portable receipt the work path is normalized and timing-dependent logs are omitted. The 56 processes include the four embedded calculations in the review notes, 16 deliberate failures of scalar interfaces, eight sets of finite sign tests, verification of every positive restart payload, and the paper and supplement checks. The source inventory hashes the named source and text extensions in [joins.py](joins.py), including the review notes. Each tree digest hashes sorted lines of file SHA-256, two spaces, the repository-relative path and LF. It excludes this generated receipt and the work directory.

The full comparison is intentionally strict. A source edit, a different library version or another valid outward rounding can change a digest. Inspect the first divergence. A digest mismatch alone cannot distinguish a changed witness from a failed mathematical inequality. A match alone cannot verify that a hand proof or implementation is correct.
