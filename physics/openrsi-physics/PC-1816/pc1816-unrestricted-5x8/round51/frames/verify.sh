#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
c++ -std=c++17 -O3 single.cpp -o "$build/single"
"$build/single"
c++ -std=c++17 -O3 one.cpp -o "$build/one"
"$build/one"
python3 -B four.py
sh projective.sh 8
