#!/usr/bin/env python3
"""Make a fixed-geometry continuation control at an exact, smaller energy."""
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('energy', help='plain positive decimal or p/q, up to 80 characters')
parser.add_argument('output', type=Path, help='new directory for the trial certificate')
args = parser.parse_args()
if len(args.energy) > 80 or not re.fullmatch(r'(?:[0-9]+(?:\.[0-9]+)?|[0-9]+/[1-9][0-9]*)', args.energy):
    parser.error('use an exact positive decimal or fraction')
baseline = Path(__file__).resolve().parents[1] / 'certificates/frontier-04605276/certificate.json'
raw = baseline.read_bytes()
if hashlib.sha256(raw).hexdigest() != '9d73a292d043daf7f99ff2b6dcb481236b0d674b0bc66a244d469b04bcc7001f':
    parser.error('frontier baseline checksum mismatch')
data = json.loads(raw)
step = Fraction(data['E']) - Fraction(args.energy)
if not 0 < Fraction(args.energy) or step <= 0:
    parser.error('choose E strictly between zero and the frontier')
data['E'] = args.energy
encoded = (json.dumps(data, indent=1) + '\n').encode()
args.output.mkdir(parents=True, exist_ok=False)
(args.output / 'certificate.json').write_bytes(encoded)
print(f'Unverified frozen-geometry trial E={Fraction(args.energy)}, decrease={step}, SHA256={hashlib.sha256(encoded).hexdigest()}')
