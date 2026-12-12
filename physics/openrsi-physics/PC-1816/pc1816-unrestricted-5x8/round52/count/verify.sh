#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B control.py
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
for size in five six
do
    c++ -O3 -std=c++17 -Wall -Wextra -pedantic "$size.cpp" -o "$build/$size"
    "$build/$size"
done
