#!/bin/sh
set -eu
cd "$(dirname "$0")"
# Includes the purity, slots, overlap and support bounds used below.
sh ../round62/verify_all.sh
python3 -B joint/verify.py
python3 -B local/verify.py
sh real/verify.sh
sh moment/verify.sh
sh phase/verify.sh
