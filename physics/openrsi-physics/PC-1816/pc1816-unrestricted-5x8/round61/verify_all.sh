#!/bin/sh
set -eu
cd "$(dirname "$0")"
# Recheck the quantitative state bound, its phase and C2 ingredients, and the
# previous five-slot and no-triple comparisons with no optimizer.
sh ../round60/stronger/replay.sh
python3 -B ../round53/triple/states.py
(
  cd ../round52/count
  python3 -B control.py
  dir=$(mktemp -d)
  trap 'rm -rf "$dir"' EXIT
  c++ -std=c++17 -O3 -Wall -Wextra -pedantic five.cpp -o "$dir/five"
  "$dir/five"
)
python3 -B slots/verify.py
python3 -B slots/filter.py
python3 -B axes/verify.py
python3 -B selection/verify.py
python3 -B selection/pin_example.py
sh count/verify.sh
sh ternary/verify.sh
python3 -B joint/verify.py
