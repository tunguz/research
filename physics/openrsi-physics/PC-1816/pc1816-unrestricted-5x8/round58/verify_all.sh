#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 -B pin/verify.py
