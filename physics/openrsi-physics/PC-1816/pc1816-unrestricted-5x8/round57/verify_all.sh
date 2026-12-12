#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B four/identities.py
python3 -B four/verify.py
python3 -B ../round51/geometry/verify.py
