"""EXACT feasibility at G = I of the 495 final master columns: I = sum c v v^dag/|v|^2
with c >= 0 rational and v exact special lines (Z[w]) whose hit masks contain the
whole column (LP vertex found by HiGHS, solved and checked in rational arithmetic).
Columns not representable by special lines alone are listed (they need plane terms)."""
import os, sys, json, time
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
ROOT='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
import numpy as np
from scipy.optimize import linprog
import n3lib as L
import step3_columns_exactI as S3
af, ae = L.config_exact(); gen = L.Gen(ae)
cols = [int(c, 16) for c in json.load(open(os.path.join(ROOT, 'round2/anystate/results/unresolved_cg2.json')))['final_columns_hex']]
gc = [S3.gram_coords(v) for v in gen.lines_e]
Gf = np.array(gc, dtype=float).T
ok, need_planes, sizes_np = 0, [], []
for c in cols:
    ls = [g for g in range(gen.nl) if (gen.masks[g] & c) == c]
    if ls:
        r = linprog(np.zeros(len(ls)), A_eq=Gf[:, ls], b_eq=np.array(S3.TARGET, float), bounds=(0, None), method='highs-ds')
        if r.status == 0:
            supp = [ls[k] for k in range(len(ls)) if r.x[k] > 1e-12]
            x = S3.exact_solve([gc[g] for g in supp], S3.TARGET) if len(supp) <= 9 else None
            if x is not None and all(t >= 0 for t in x):
                for i in range(9): assert sum(x[k]*gc[g][i] for k, g in enumerate(supp)) == S3.TARGET[i]
                ok += 1; continue
    need_planes.append(c); sizes_np.append(bin(c).count('1'))
out = {'n_cols': len(cols), 'exact_by_special_lines': ok, 'need_plane_terms': len(need_planes),
       'sizes_need_planes': sorted(sizes_np), 'label': 'exact for the counted columns'}
json.dump(out, open(os.path.join(HERE, 'step14_exact_columns.json'), 'w'), indent=1)
print(json.dumps(out))
