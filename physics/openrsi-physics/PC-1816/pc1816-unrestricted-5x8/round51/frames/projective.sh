#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
limit=${1:-8}
c++ -std=c++17 -O3 projective.cpp -o "$build/projective"
"$build/projective" "$limit" > "$build/data"
python3 -B check_projective.py "$limit" "$build/data"
