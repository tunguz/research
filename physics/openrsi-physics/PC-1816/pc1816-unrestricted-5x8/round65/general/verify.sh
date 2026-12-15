#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B ../../round61/slots/verify.py
for test in profiles stars; do
  c++ -std=c++17 -Wall -Wextra -pedantic -O3 "$test.cpp" -o "$tmp/$test"
done
python3 -B profiles.py >"$tmp/forms"
"$tmp/profiles" <"$tmp/forms"
"$tmp/stars"
