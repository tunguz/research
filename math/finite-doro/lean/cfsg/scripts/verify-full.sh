#!/bin/sh
# Run after preparing the sparse checkout and caches as described in README.md.
set -eu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
case "${1:-}" in
  ''|--stock) ;;
  *) echo "Usage: $0 [--stock]" >&2; exit 2 ;;
esac
lake build
python3 -B scripts/audit.py
xargs lake build < scripts/upstream-tau.txt
python3 -B scripts/restore-upstream.py
lake env lean --run scripts/CheckCached.lean
python3 -B scripts/rebuild-roots.py
lake env lean --run scripts/ElabFull.lean
if [ "${1:-}" = --stock ]; then
  python3 -B scripts/modular.py -j "${DORO_JOBS:-4}" --overlay .lake/verification/rebuilt
  LEAN_PATH="$PWD/.lake/modular:$(lake env printenv LEAN_PATH)" lean scripts/CheckFull.lean
fi
