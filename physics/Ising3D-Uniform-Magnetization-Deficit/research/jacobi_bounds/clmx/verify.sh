#!/bin/sh
# Run from anywhere in this repository with the pinned Lean toolchain on PATH.
# python3 >= 3.11. Each stage stops at the first unexpected failure.
set -eu
if [ "$#" -eq 0 ]; then
  echo "Supply at least one stage from clmx_verification.md" >&2
  exit 2
fi
src=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$src/../../.." && pwd)
cd "$root"
work="$root/.tools/clmx"
proof="$work/proof"
ev="$work/evidence"
py=${PYTHON:-python3}
mkdir -p "$work/local" "$ev"
export LEAN_ABORT_ON_PANIC=1
unset LEAN_PATH
lean --version | grep -F 0b77e12952ad39077d80d8bd6b66d601f225c321
date -u

compile() (
  export LEAN_PATH="$work/local:$(cat "$work/lp")"
  cd "$src"
  for m do
    echo "Compiling $m"
    lean -j2 -s262144 -o "$work/local/$m.olean" "$m.lean"
  done
)

expected_failure() {
  desc=$1
  shift
  if "$@" > "$work/$desc.log" 2>&1; then
    echo "Unexpected success in $desc" >&2
    exit 1
  fi
  case "$desc" in
    negative) grep -Fx "uncaught exception: Illegal axiom detected: 'sorryAx'" "$work/$desc.log" ;;
    nanoda-negative) grep -Fx 'Error: export file declares unpermitted axiom "sorryAx"' "$work/$desc.log" ;;
    *) exit 2 ;;
  esac
}

for stage do
  echo "Starting $stage"
  case "$stage" in
    fetch)
      "$py" "$src/fetch.py" "$proof"
      (cd "$proof"
       export MATHLIB_CACHE_DIR="$work/mathlib-cache"
       lake exe cache get
       lake env printenv LEAN_PATH > "$work/lp")
      ;;
    sources)
      "$py" "$src/fetch.py" "$proof"
      "$py" -I "$src/../clmx_scan.py" "$proof"
      ;;
    build)
      (cd "$proof"
       LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-21} lake --no-ansi --fail-fast build +UniqueCFT.Comparator.Unique:olean)
      ;;
    challenge) "$py" "$src/exports.py" challenge ;;
    controls)
      expected_failure negative lean -s65536 --run "$src/Compare.lean" "$ev/challenge.jsonl" "$ev/challenge.jsonl"
      expected_failure nanoda-negative "$py" "$src/nanoda.py" "$ev/challenge.jsonl"
      ;;
    bridge)
      compile AxialGrowth FieldPair FieldGKS FieldLower FieldUpper FieldLimit FieldTransfer Isotherm
      ;;
    reference)
      compile FieldStatement
      "$py" "$src/exports.py" reference
      ;;
    link) compile MagneticExponent ;;
    export-solution|export-field)
      "$py" "$src/exports.py" "${stage#export-}"
      ;;
    compare-solution)
      lean -s65536 --run "$src/Compare.lean" "$ev/challenge.jsonl" "$ev/solution.jsonl"
      ;;
    compare-field)
      lean -s65536 --run "$src/Compare.lean" "$ev/challenge.jsonl" "$ev/field.jsonl" "$ev/reference.jsonl"
      ;;
    kernel-solution|kernel-field)
      leanchecker --from-export "$ev/${stage#kernel-}.jsonl"
      ;;
    rust-solution|rust-field)
      "$py" "$src/nanoda.py" "$ev/${stage#rust-}.jsonl"
      ;;
    replay-solution)
      LEAN_PATH=$(cat "$work/lp") lean -j2 -s262144 --run "$src/Replay.lean"
      ;;
    replay-field)
      LEAN_PATH="$work/local:$(cat "$work/lp")" lean -j2 -s262144 --run "$src/Replay.lean" \
        MagneticExponent Ising3D.critical_isotherm_exponent
      ;;
    *) echo "Unknown stage $stage" >&2; exit 2 ;;
  esac
  echo "Passed $stage"
  date -u
done
