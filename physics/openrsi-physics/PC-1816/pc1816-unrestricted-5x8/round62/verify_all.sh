#!/bin/sh
set -eu
cd "$(dirname "$0")"
# Shared spectral bound, including C2, then the earlier slot and private-word tests.
sh ../round60/stronger/replay.sh
python3 -B ../round61/slots/verify.py
python3 -B ../round61/slots/filter.py
python3 -B ../round61/selection/verify.py
python3 -B ../round53/triple/states.py
python3 -B geometry/moment.py
sh gram/verify.sh
python3 -B geometry/verify.py
python3 -B geometry/pairs.py
sh coupled/verify.sh
sh count/verify.sh
