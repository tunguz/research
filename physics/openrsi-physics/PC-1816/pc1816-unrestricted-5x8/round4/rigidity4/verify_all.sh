#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
echo "=== 1/5 Reversed Titov 4,095-subset exact classification (Z[omega]) ==="
python3 -B verify_titov_reversed.py
echo "=== 2/5 Quantitative Hesse local rigidity radii (Q(sqrt(3))) ==="
python3 -B verify_hesse_radius.py
echo "=== 3/5 Global Haagerup 4-torus rigidity (exact Machin/Taylor + Z[sqrt(3)]) ==="
python3 -B verify_hadamard4_global.py cert_hadamard4.json.gz
echo "=== 4/5 Three continuous real O(3) four-basis families (pure int/Q) ==="
python3 -B verify_real_families.py cert_real_families.json.gz
echo "=== 5/5 Born-weighted 4-state theorems, barriers & O(3) 4th moment (pure Q) ==="
python3 -B verify_born_theorems.py
echo "=== ALL 5 EXACT VERIFIERS PASSED ==="
