#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
c++ -std=c++17 -Wall -Wextra -pedantic -O3 verify.cpp -o "$build/check"
"$build/check"
c++ -std=c++17 -Wall -Wextra -pedantic -O3 anchor.cpp -o "$build/anchor"
"${PYTHON:-python3}" -B replay.py "$build/anchor"
