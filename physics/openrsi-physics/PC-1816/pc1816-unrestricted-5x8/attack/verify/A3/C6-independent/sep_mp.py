"""Track the coincident-pair separation of a realization during high-precision refinement.
Usage: python -B sep_mp.py CORE DPS STEPS"""
import json, sys
import numpy as np
import mpmath as mp
sys.path.insert(0, '.')
import indep_real as R
import mp_refine2 as M
k, dps, steps = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
mp.mp.dps = dps
M.EBmp = [[[mp.mpc(complex(R.EB[q, a, b])) for b in range(3)] for a in range(3)] for q in range(9)]
st = json.load(open('../../../state/cegar5x8/results/state.json'))
rows = {r['core']: r for r in (json.loads(l) for l in open('results/indep_run1.jsonl'))}
b = rows[k]['box_best']
core = R.Core([tuple(map(tuple, e)) for e in st['cores'][k]])
P = core.P
U = [[[mp.mpc(z[0], z[1]) for z in row] for row in Ux] for Ux in b['U']]
g = [mp.mpf(1), mp.mpf(b['g'][1]) / b['g'][0], mp.mpf(b['g'][2]) / b['g'][0]]
for x in range(P):
    cols = []
    for i in range(3):
        v = [U[x][a][i] for a in range(3)]
        for c in cols:
            ip = mp.fsum(mp.conj(c[a]) * v[a] for a in range(3)); v = [v[a] - ip * c[a] for a in range(3)]
        nv = mp.sqrt(mp.fsum(abs(v[a]) ** 2 for a in range(3))); cols.append([v[a] / nv for a in range(3)])
    U[x] = [[cols[i][a] for i in range(3)] for a in range(3)]
def minsep(U):
    best, pair = mp.mpf(1), None
    for x in range(P):
        for y in range(x + 1, P):
            for i in range(3):
                for j in range(3):
                    o = abs(mp.fsum(mp.conj(U[x][a][i]) * U[y][a][j] for a in range(3))) ** 2
                    if 1 - o < best: best, pair = 1 - o, ((x, i), (y, j))
    return best, pair
r = M.residual(core, U, g); nr = mp.sqrt(mp.fsum(v * v for v in r))
out = []
for s in range(steps):
    sp, pr = minsep(U)
    print(s, 'log10 resid %.1f' % float(mp.log10(nr)), 'min sep', mp.nstr(sp, 8), pr, flush=True)
    out.append((float(mp.log10(nr)), mp.nstr(sp, 12), str(pr)))
    if nr < mp.mpf(10) ** (-(dps - 8)): break
    J = M.jacobian(core, U, g); rv = mp.matrix(r); JJ0 = J * J.T; mu = nr
    for att in range(12):
        JJ = JJ0.copy()
        for q in range(JJ.rows): JJ[q, q] += mu
        y = mp.lu_solve(JJ, rv); d = -(J.T * y)
        U2 = []
        for x in range(P):
            A = [[mp.fsum(d[9 * x + q] * M.EBmp[q][a][bb] for q in range(9)) for bb in range(3)] for a in range(3)]
            U2.append(M.matmul(U[x], M.cayley(A)))
        g2 = [g[0], g[1] + d[9 * P], g[2] + d[9 * P + 1]]
        r2 = M.residual(core, U2, g2); nr2 = mp.sqrt(mp.fsum(v * v for v in r2))
        if nr2 < nr: U, g, r, nr = U2, g2, r2, nr2; break
        mu *= 100
sp, pr = minsep(U)
print('final log10 resid %.1f' % float(mp.log10(nr)), 'min sep', mp.nstr(sp, 12), pr)
out.append((float(mp.log10(nr)), mp.nstr(sp, 12), str(pr)))
json.dump({'core': k, 'dps': dps, 'history': out}, open(f'results/sep_mp_{k}.json', 'w'), indent=1)
