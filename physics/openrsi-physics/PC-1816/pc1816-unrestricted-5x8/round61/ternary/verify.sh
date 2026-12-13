#!/bin/sh
set -eu
cd "$(dirname "$0")"
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
c++ -O3 -std=c++17 -Wall -Wextra -pedantic verify.cpp -o "$dir/check"
python3 -B control.py
python3 -B replay.py "$dir/check"
