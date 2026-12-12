#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
c++ -std=c++17 -O3 -pthread search.cpp -o "$build/search"
"$build/search" "${WORKERS:-8}"
