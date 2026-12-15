#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
c++ -std=c++17 -Wall -Wextra -pedantic -O3 verify.cpp -o "$build/verify"
"${PYTHON:-python3}" -B replay.py "$build/verify"
