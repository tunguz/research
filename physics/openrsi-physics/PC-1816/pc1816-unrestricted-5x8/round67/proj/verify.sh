#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
old=../../review/progress60/unfinished
# Reuse the archived diagram generator and cover engine, excluding the batch driver.
sed '/^int main(/,$d' "$old/batchp.cpp" > "$temp/search.hpp"
c++ -std=c++17 -O3 -I"$temp" -I"$old" check.cpp -o "$temp/test"
"$temp/test"
