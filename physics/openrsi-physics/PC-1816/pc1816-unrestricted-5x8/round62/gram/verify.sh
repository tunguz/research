#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B incidence.py
python3 -B robust.py
