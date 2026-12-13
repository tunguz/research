#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
c++ -std=c++17 -O3 -Wall -Wextra -pedantic squares.cpp -o "$build/squares"
c++ -std=c++17 -O3 -Wall -Wextra -pedantic complete.cpp -o "$build/complete"
"$build/squares" >"$build/masks"
python3 -B compare.py <"$build/masks"
python3 -B classify.py <"$build/masks" >"$build/remaining"
python3 -B complete.py "$build/complete" <"$build/remaining"
