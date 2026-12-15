#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
c++ -O3 -Wall -Wextra -pedantic -std=c++17 verify.cpp -o "$tmp/check"
"$tmp/check"
