#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
c++ -O3 -std=c++17 -Wall -Wextra -pedantic verify.cpp -o "$build/check"
"$build/check"
