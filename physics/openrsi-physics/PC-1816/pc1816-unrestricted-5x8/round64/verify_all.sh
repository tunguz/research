#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "${1:-}" != --new-only ]; then
    sh ../round63/verify_all.sh
fi
python3 -B ratios/verify.py
sh geometry/verify.sh
sh strips/verify.sh
sh overlap/verify.sh
sh unit/verify.sh
