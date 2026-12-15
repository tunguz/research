#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B identities.py
temp=$(mktemp -d)
trap 'rm -f "$temp/arcs"; rmdir "$temp"' EXIT
c++ -std=c++17 -O3 -Wall -Wextra -pedantic arcs.cpp -o "$temp/arcs"
"$temp/arcs"
