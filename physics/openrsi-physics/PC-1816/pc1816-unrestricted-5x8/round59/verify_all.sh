#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
${CXX:-c++} -std=c++17 -O3 -pthread ${CXXFLAGS:-} cross/enumerate.cpp -o "$build/enumerate"
"$build/enumerate" "${WORKERS:-6}" > "$build/covers.txt"
python3 -B cross/verify.py "$build/covers.txt"
