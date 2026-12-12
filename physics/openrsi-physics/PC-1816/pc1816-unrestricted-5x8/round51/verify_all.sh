#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B geometry/verify.py
python3 -B pair/verify.py
python3 -B lower/verify.py
python3 -B cover/verify.py
sh frames/verify.sh
python3 -B frames/noedge.py
sh five/verify.sh
python3 -B fourth/verify.py
