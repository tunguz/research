#!/usr/bin/env python3
"""Turn a finished piece run (data/piece_TAG.json with best dual) into an exact
certificate: floor the dual to multiples of 1/D, run cert_piece_gen.py (no ball),
optionally map it to all symmetric images, and verify each with verify_piece.py.
Usage: finish_piece.py TAG EXTRA_INT.json D [--images]"""
import json
import os
import subprocess
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable


def main():
    tag, extra, D = sys.argv[1], sys.argv[2], int(sys.argv[3])
    images = '--images' in sys.argv
    d = json.load(open(os.path.join(HERE, 'data', 'piece_%s.json' % tag)))
    mu = {k: float(np.floor(v * D)) / D for k, v in d['mu'].items() if np.floor(v * D) > 0}
    mf = os.path.join(HERE, 'data', 'mu_%s_%d.json' % (tag, D))
    json.dump({'mu': mu, 'source': 'piece_%s best dual floored to 1/%d' % (tag, D),
               'farley_lb': d.get('best_lb'), 'best_cap': d.get('best_cap')}, open(mf, 'w'))
    out = os.path.join(HERE, 'cert', '%s.json' % tag)
    log = open(os.path.join(HERE, 'logs', 'cert_%s.log' % tag), 'w')
    subprocess.run([PY, os.path.join(HERE, 'cert_piece_gen.py'), mf, str(D), '0', '1',
                    os.path.join(HERE, 'cert', 'exact_cuts_c1.json'), extra, out], stdout=log, stderr=log, cwd=HERE)
    files = [out]
    if images:
        subprocess.run([PY, os.path.join(HERE, 'cert_transform.py'), out, 'all',
                        os.path.join(HERE, 'cert', '%s_img' % tag)], stdout=log, stderr=log, cwd=HERE)
        files = sorted(f for f in os.listdir(os.path.join(HERE, 'cert')) if f.startswith('%s_img_' % tag))
        files = [os.path.join(HERE, 'cert', f) for f in files]
    for f in files:
        r = subprocess.run(['python3', '-B', os.path.join(HERE, 'verify_piece.py'), f], capture_output=True, text=True)
        print(f, r.stdout.strip()[:200], file=log, flush=True)
        print(f, r.stdout.strip()[:160], flush=True)


if __name__ == '__main__':
    main()
