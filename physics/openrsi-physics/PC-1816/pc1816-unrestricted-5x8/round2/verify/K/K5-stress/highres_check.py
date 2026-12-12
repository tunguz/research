"""K5: high-resolution exact re-evaluation of the best candidate per spectrum next to the band frame through the
same z-slice integrator (systematic error cancels).  Writes results/highres_check.json."""
import json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import measure as M
an = json.load(open(os.path.join(HERE, 'results', 'analysis.json')))
recs = {}
import glob
for f in glob.glob(os.path.join(HERE, 'results', 'search_*.jsonl')):
    for line in open(f):
        r = json.loads(line); recs.setdefault(r['tag'], []).append(r)
out = {}
for tag, rs in recs.items():
    s = np.array(rs[0]['s'])
    rs.sort(key=lambda r: -r['grid200k'])
    vals = []
    for r in rs[:3]:
        p, P, q = np.array(r['p']), np.array(r['P']), np.array(r['q'])
        vals.append(M.exact_measure(p, P, q, s, Nz=60000, refine=400))
    Vb = M.frame_from_data([(s[0], [0, 0, 1], 0.0), (s[1], [0, 0, -1], s[2])], s)
    bb = M.exact_measure(*M.frame_data(Vb), s, Nz=60000, refine=400)
    out[tag] = dict(s=list(s), top3_exact_hr=vals, band_frame_same_integrator=bb, band_closed=M.band_value(s),
                    max_minus_band=max(vals) - bb)
    print('%-9s top3=%s band_int=%.9f band_closed=%.9f max-band=%.2e' % (tag, ['%.9f' % v for v in vals], bb,
          M.band_value(s), max(vals) - bb), flush=True)
json.dump(out, open(os.path.join(HERE, 'results', 'highres_check.json'), 'w'), indent=1)
