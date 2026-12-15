#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "${1:-}" != --new-only ]; then
    sh ../round60/stronger/replay.sh
    python3 -B ../round65/purity/verify.py
fi
python3 -B spectral/identities.py
python3 -B spectral/sample.py
python3 -B moments/verify.py
python3 -B ../round51/geometry/verify.py
python3 -B remaining/cabello.py
