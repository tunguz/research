#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B control.py
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
c++ -std=c++17 -pthread -O3 -Wall -Wextra -pedantic verify.cpp -o "$dir/check"
"$dir/check" "${WORKERS:-4}"
