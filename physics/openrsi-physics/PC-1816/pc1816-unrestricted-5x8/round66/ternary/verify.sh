#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for code in ordinary reciprocal; do
    c++ -std=c++17 -Wall -Wextra -pedantic -O3 "$code.cpp" -o "$tmp/$code"
    "$tmp/$code"
done
