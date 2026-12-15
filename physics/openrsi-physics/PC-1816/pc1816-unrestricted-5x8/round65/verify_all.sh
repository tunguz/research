#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "${1:-}" != --new-only ]; then
    sh ../round63/verify_all.sh
    sh ../round61/count/verify.sh
    sh ../round64/unit/verify.sh
fi
python3 -B purity/verify.py
python3 -B purity/filter.py
sh general/verify.sh
sh unforced/verify.sh
sh paired/verify.sh
