#!/bin/sh
# Use Lake for the pinned dependencies. Run the project one module per Lean process.
set -eu
cd "$(dirname "$0")"
if [ -x "$PWD/../.tools/mag/bin/lake" ]; then
  export PATH="$PWD/../.tools/mag/bin:$PATH"
fi
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
  lake exe cache get
fi
# Each upstream root is a literal, standalone import.
deps=$(LC_ALL=C awk '/^import (Ising|Mathlib)\./ { print "+" $2 ":olean" }' Turns/*.lean | LC_ALL=C sort -u)
[ -n "$deps" ]
lake --log-level=error build $deps
exec lake env python3 scripts/check_lean.py "$@"
