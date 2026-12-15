#!/bin/sh
set -eu
cd "$(dirname "$0")"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
old=../../review/progress60/unfinished
# Reuse two checked engines without their main functions.
sed '/^int main(/,$d' "$old/batchp.cpp" > "$temp/search.hpp"
sed '/^int main(/,$d' ../../round67/proj/check.cpp > "$temp/colored.hpp"
c++ -std=c++17 -O3 -I"$temp" -I"$old" check.cpp -o "$temp/test"
"$temp/test"
c++ -std=c++17 -O3 -I"$temp" -I"$old" deferred.cpp -o "$temp/deferred"
"$temp/deferred"
c++ -std=c++17 -O3 -I"$temp" -I"$old" copies.cpp -o "$temp/copies"
"$temp/copies"
