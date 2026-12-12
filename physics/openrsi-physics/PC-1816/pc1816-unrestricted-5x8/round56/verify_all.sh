#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
${CXX:-c++} -std=c++17 -O3 -pthread ${CXXFLAGS:-} seven/verify.cpp -o "$build/verify"
"$build/verify" "${WORKERS:-8}"
