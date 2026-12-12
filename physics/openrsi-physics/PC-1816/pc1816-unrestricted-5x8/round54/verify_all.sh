#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B caps/verify.py
python3 -B caps/control.py
python3 -B condition/verify.py
