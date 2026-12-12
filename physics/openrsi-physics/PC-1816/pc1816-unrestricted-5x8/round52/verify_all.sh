#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B repeats/verify.py
python3 -B active/verify.py
python3 -B near/near.py
python3 -B barrier/verify.py
python3 -B barrier/hesse.py
sh count/verify.sh
