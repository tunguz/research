#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B triple/verify.py
python3 -B triple/states.py
python3 -B triple/control.py
python3 -B repeats/verify.py
(cd ../round6/rigidity_c2 && python3 -B verify_c2_4outcome.py)
