#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
c++ -std=c++17 -O3 -Wall -Wextra -pedantic verify.cpp -o "$build/check"
python3 -B profiles.py "$build/check"
