#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B circle/verify.py
python3 -B circle/orbits.py
python3 -B pin/verify.py
sh covers/verify.sh
sh projective/verify.sh
