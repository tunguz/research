#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B state/verify.py
python3 -B covers/verify.py
python3 -B conic/verify.py
python3 -B pin/verify.py
sh proj/verify.sh
