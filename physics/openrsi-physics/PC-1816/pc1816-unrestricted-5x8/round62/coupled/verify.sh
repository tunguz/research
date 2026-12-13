#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B balanced.py
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
c++ -std=c++17 -Wall -Wextra -pedantic -O3 verify.cpp -o "$dir/check"
"$dir/check"
