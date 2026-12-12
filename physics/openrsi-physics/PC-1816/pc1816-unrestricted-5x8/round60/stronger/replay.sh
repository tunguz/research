#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B ../four/identities.py
(cd ../../round6/rigidity_c2 && python3 -B verify_c2_4outcome.py)
python3 -B verify.py
