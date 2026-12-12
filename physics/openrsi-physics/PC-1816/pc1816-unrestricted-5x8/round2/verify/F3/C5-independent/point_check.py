#!/usr/bin/env python3
"""Check that every tested point of track F3 is G_t = I/3 + t (G_ext - I/3) for the extreme
point G_ext of W named in its label (data/wclass.json: extreme_points 'dir' or diag_slice
'D<theta>'), and report the spectra / s3/s1 of the points (state conditions of section 1.1).
Also lists, per orbit, which labels were tested.  Reads the track's data only."""
import json
import os
import re

import numpy as np

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
OUT = os.path.dirname(os.path.abspath(__file__))


def Gfrom(spec):
    return np.array([[complex(*z) for z in row] for row in spec])


def main():
    wc = json.load(open(os.path.join(FAM, 'data', 'wclass.json')))
    recs = []
    for fn in ('points2.jsonl', 'points2b.jsonl', 'points2_near.jsonl', 'points2_near_b.jsonl'):
        for l in open(os.path.join(FAM, 'data', fn)):
            r = json.loads(l)
            r['file'] = fn
            recs.append(r)
    I3 = np.eye(3) / 3
    rows = []
    worst = 0.0
    for r in recs:
        if r['point'] == 'I3':
            d = float(np.abs(Gfrom(r['G']) - I3).max())
            rows.append({'name': r['name'], 'point': 'I3', 'dev': d})
            worst = max(worst, d)
            continue
        mt = re.match(r'(.+)_t([0-9.]+)$', r['point'])
        lab, t = mt.group(1), float(mt.group(2))
        w = wc[r['name']]
        Ge = None
        if lab.startswith('D') and lab[1:].isdigit():
            for p in w['diag_slice']:
                if int(p['theta_deg']) == int(lab[1:]):
                    Ge = np.diag(p['diag']).astype(complex)
        else:
            for p in w['extreme_points']:
                if p['dir'] == lab:
                    Ge = Gfrom(p['G'])
        if Ge is None:
            rows.append({'name': r['name'], 'point': r['point'], 'dev': None, 'note': 'extreme point not found'})
            continue
        Gt = I3 + t * (Ge - I3)
        G = Gfrom(r['G'])
        d = float(np.abs(G - Gt).max())
        worst = max(worst, d)
        ev = np.sort(np.linalg.eigvalsh((G + G.conj().T) / 2))[::-1]
        s = np.sqrt(np.maximum(ev, 0))
        rows.append({'name': r['name'], 'point': r['point'], 't': t, 'file': r['file'], 'dev': d,
                     'eig': ev.tolist(), 's3_over_s1': float(s[2] / s[0]),
                     'triangle_ok': bool(s[0] < s[1] + s[2]),
                     'tr': float(np.trace(G).real), 'min_eig_Gext': float(np.linalg.eigvalsh((Ge + Ge.conj().T) / 2).min())})
    nonI = [x for x in rows if x['point'] != 'I3']
    summ = {'records': len(rows), 'nonI_records': len(nonI),
            'distinct_nonI': len({(x['name'], x['point']) for x in nonI}),
            'max_abs_dev_from_construction': worst,
            'not_found': [x for x in rows if x.get('dev') is None],
            't_values': sorted({x['t'] for x in nonI}),
            'min_s3_over_s1': min(x['s3_over_s1'] for x in nonI),
            'all_triangle_ok': all(x['triangle_ok'] for x in nonI),
            'min_eig': min(min(x['eig']) for x in nonI), 'max_eig': max(max(x['eig']) for x in nonI),
            'trace_range': [min(x['tr'] for x in nonI), max(x['tr'] for x in nonI)]}
    json.dump({'summary': summ, 'rows': rows}, open(os.path.join(OUT, 'point_check.json'), 'w'), indent=1)
    print(json.dumps(summ, indent=1))


if __name__ == '__main__':
    main()
