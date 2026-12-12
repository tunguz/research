import json, numpy as np
from fl_common import *
S = Setup()
d = np.load('closed_600.npz'); packed, sizes = d['packed'], d['sizes']
recs = [json.loads(l) for l in open('pool600_wtest.jsonl')]
big = [r for r in recs if r.get('meetsW') or r.get('meetsW') is None]
def gtype(g):
    if g >= S.nl:
        a = S.plane_rays[g - S.nl]; s = [i for i, r in enumerate(S.C.rays) if abs(abs(np.vdot(r, a)) - 1) < 1e-8][0]
        return 'P%s' % (S.C.slot[s],)
    inc = S.C.incidence(S.lines[g]); k = len(inc)
    sett = len(set(S.C.slot[s][0] for s in inc))
    return 'L%d/%d' % (k, sett)
I3 = np.eye(3)
fc = FastCone(S, I3)
out = []
for r in sorted(big, key=lambda r: -r['size']):
    T = bool_to_bits(np.unpackbits(packed[r['i']])[:NW].astype(bool))
    E = S.elig(T); gl = S.gen_list(E)
    atI = fc.feasible(E)
    types = sorted(gtype(g) for g in gl)
    # dimension of span of generator matrices
    vecs = [S.line_vec[g] for g in gl if g < S.nl] + [S.plane_blocks[g - S.nl][:, j] for g in gl if g >= S.nl for j in range(4)]
    dim = np.linalg.matrix_rank(np.array(vecs), tol=1e-9)
    print(r['size'], 'meetsW', r.get('meetsW'), r.get('status', ''), 'I/3 feasible', atI, 'span-dim', dim, 'G33 [%.4f, %s]' % (r.get('G33min', np.nan), r.get('G33max')), types)
    out.append({'i': r['i'], 'size': r['size'], 'gens': gl, 'types': types, 'feasible_at_I': atI, 'span_dim': int(dim), 'meetsW': r.get('meetsW')})
json.dump(out, open('big_wmeeting_600.json', 'w'), indent=0)
