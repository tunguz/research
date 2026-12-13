#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
c++ -std=c++17 -O3 -Wall -Wextra -pedantic rup.cpp -o "$build/rup"
python3 -B cases.py > "$build/cases"
"$build/rup" < "$build/cases"
