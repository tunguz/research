#!/usr/bin/env python3
"""C3-stress positive controls for the track's own pipeline (fast_lb.job,
imported unmodified): configurations with KNOWN games must (a) have no
'unexcludable word' and (b) never get a lower bound above their known cover.
  e57  [0,10,13,18,21]  Cabello (9 Bob settings suffice)     -> run with thr 9.0
  real2 [0,22,23,24,25] real Cabello analogue (11 suffice,
        followup/README exact construction)                 -> run with thr 11.0
A bound > 9 (resp. > 11) would prove the bounding method unsound.
One process.  Writes positive_controls.jsonl."""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
sys.path.insert(0, os.path.join(ROOT, 'attack', 'povm', 'survivors'))


def main():
    import fast_lb
    out = os.path.join(HERE, 'positive_controls.jsonl')
    cases = [('e57', (0, 10, 13, 18, 21), 9.0), ('real2', (0, 22, 23, 24, 25), 11.0),
             ('u12', (0, 19, 25, 47, 53), 9.0)]
    for lib, idx, thr in cases:
        t = time.time()
        rec = fast_lb.job((lib, idx, (150, 243), thr, 300))
        rec['control_known_cover'] = thr
        rec['control_violated'] = (rec.get('lb') is not None and rec['lb'] > thr + 1e-6)
        with open(out, 'a') as f:
            f.write(json.dumps(rec) + '\n')
        print(lib, idx, 'lb', rec.get('lb'), 'unexcl', rec.get('unexcludable_words'), rec.get('subset_tries'),
              rec.get('full'), 'VIOLATED' if rec['control_violated'] else 'ok', '%.0fs' % (time.time() - t), flush=True)


if __name__ == '__main__':
    main()
