#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B four/identities.py
python3 -B four/verify.py
(cd ../round52/count && sh verify.sh)
sh stronger/replay.sh
