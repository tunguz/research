"""Exhaustive column enumeration at G = I for the 4-MUB configuration (independent of the track code).
Generators: 12 planes a^perp (a = Alice ray) and the special lines (common perpendiculars of pairs of
non-parallel rays).  Any Bob POVM element killing >= 1 vector of each word of T has range inside a
plane a^perp (all words of T contain a) or along a special line, so the excludable sets are exactly
T(E) = cap_{e in E} kill(e) for generator sets E with I in cone(E).
We enumerate all closed word sets (intersections of kill sets), test feasibility of E(T) (LP if E has
only lines, SDP otherwise), keep maximal feasible T, then solve the fractional cover LP and integer
cover MILP over ALL maximal columns.
"""
import json, time, itertools
import numpy as np
import cvxpy as cp
from scipy.optimize import linprog, milp, LinearConstraint, Bounds
import sys, itertools
import numpy as np
from mub_common import plane_basis
GAME = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/followup/real-analogue-game.json'
_g = json.load(open(GAME))
RAYS = [[np.array(r['vector'], dtype=complex) / np.linalg.norm(r['vector']) for r in B] for B in _g['alice']]
NB = len(RAYS)
WORDS = list(itertools.product(range(3), repeat=NB))
PLANES = [[plane_basis(RAYS[x][i]) for i in range(3)] for x in range(NB)]
rays = [(x, i, RAYS[x][i]) for x in range(NB) for i in range(3)]


def same_ray(u, v):
    return abs(abs(np.vdot(u, v)) - 1) < 1e-9


def perp(u, v):
    c = np.cross(u.conj(), v.conj())  # c orthogonal (Hermitian) to u and v
    return c / np.linalg.norm(c)


lines = []
for (x, i, u), (y, j, v) in itertools.combinations(rays, 2):
    c = perp(u, v)
    assert abs(np.vdot(u, c)) < 1e-12 and abs(np.vdot(v, c)) < 1e-12
    if not any(same_ray(c, d) for d in lines):
        lines.append(c)
print('special lines', len(lines))
NW = len(WORDS)


def kill_line(c):
    m = 0
    for k, w in enumerate(WORDS):
        if any(abs(np.vdot(RAYS[x][w[x]], c)) < 1e-9 for x in range(NB)):
            m |= 1 << k
    return m


def kill_plane(x, i):
    m = 0
    for k, w in enumerate(WORDS):
        if w[x] == i:
            m |= 1 << k
    return m


GENS = [('L', c, kill_line(c)) for c in lines] + [('P', (x, i), kill_plane(x, i)) for x in range(NB) for i in range(3)]
inc = sorted(bin(g[2]).count('1') for g in GENS)
print('kill-set sizes', inc)


def herm_vec(M):
    # real 9-vector of Hermitian matrix
    return np.array([M[0, 0].real, M[1, 1].real, M[2, 2].real, M[0, 1].real, M[0, 1].imag, M[0, 2].real,
                     M[0, 2].imag, M[1, 2].real, M[1, 2].imag])


def feasible(E):
    """I in cone(E)?  returns (bool, how, margin)."""
    Ls = [GENS[g][1] for g in E if GENS[g][0] == 'L']
    Ps = [GENS[g][1] for g in E if GENS[g][0] == 'P']
    if not Ps:
        if not Ls:
            return False, 'lp', None
        A = np.array([herm_vec(np.outer(c, c.conj())) for c in Ls]).T
        b = herm_vec(np.eye(3))
        r = linprog(np.zeros(len(Ls)), A_eq=A, b_eq=b, bounds=[(0, None)] * len(Ls), method='highs')
        return r.status == 0, 'lp', r.status
    # SDP dual: min tr Z s.t. compressions >= 0, -I <= Z <= I
    Z = cp.Variable((3, 3), hermitian=True)
    cons = [Z << np.eye(3), Z >> -np.eye(3)]
    for c in Ls:
        cons.append(cp.real(c.conj() @ Z @ c) >= 0)
    for (x, i) in Ps:
        U = PLANES[x][i]
        cons.append(U.conj().T @ Z @ U >> 0)
    pr = cp.Problem(cp.Minimize(cp.real(cp.trace(Z))), cons)
    v = None
    for solver, kw in ((cp.CLARABEL, {}), (cp.SCS, {'eps': 1e-9, 'max_iters': 200000})):
        try:
            pr.solve(solver=solver, **kw)
            if pr.status in ('optimal', 'optimal_inaccurate'):
                v = pr.value
                break
        except Exception:
            continue
    if v is None:
        return True, 'sdp-fail', -1e-7   # conservative: treat as feasible, flagged ambiguous
    return v > -1e-6, 'sdp', v


def E_of(T):
    return tuple(g for g, (_, _, m) in enumerate(GENS) if (m & T) == T)


if __name__ == '__main__':
    t0 = time.time()
    ALL = (1 << NW) - 1
    # all closed sets = intersections of kill sets (BFS)
    closed = {ALL}
    frontier = [ALL]
    while frontier:
        nf = []
        for T in frontier:
            for _, _, m in GENS:
                U = T & m
                if U and U not in closed:
                    closed.add(U); nf.append(U)
        frontier = nf
    closed = sorted(closed, key=lambda T: -bin(T).count('1'))
    print('closed nonempty word sets', len(closed), '%.0fs' % (time.time() - t0), flush=True)
    feas = {}
    amb = []
    maximal = []
    nskip = 0
    for idx, T in enumerate(closed):
        if idx % 5000 == 0:
            print('  progress', idx, 'tests', len(feas), 'maximal', len(maximal), '%.0fs' % (time.time() - t0), flush=True)
        if any((T & M) == T for M in maximal):
            nskip += 1
            continue
        E = E_of(T)
        if E in feas:
            ok = feas[E][0]
        else:
            feas[E] = feasible(E)
            ok = feas[E][0]
            if feas[E][1].startswith('sdp') and -1e-5 < feas[E][2] < -1e-8:
                amb.append((T, E, feas[E][2]))
        if ok and not any((T & M) == T for M in maximal):
            maximal.append(T)
    print('feasibility tests', len(feas), 'ambiguous SDP', len(amb), '%.0fs' % (time.time() - t0), flush=True)
    sizes = sorted((bin(M).count('1') for M in maximal), reverse=True)
    print('maximal feasible columns', len(maximal), 'sizes', sizes[:40], flush=True)
    # fractional cover LP over all maximal columns
    A = np.zeros((NW, len(maximal)))
    for j, M in enumerate(maximal):
        for k in range(NW):
            if (M >> k) & 1:
                A[k, j] = 1
    r = linprog(np.ones(len(maximal)), A_ub=-A, b_ub=-np.ones(NW), bounds=[(0, None)] * len(maximal), method='highs')
    print('fractional cover', r.fun, flush=True)
    duals = -r.ineqlin.marginals
    mi = milp(np.ones(len(maximal)), constraints=LinearConstraint(A, 1, np.inf), integrality=np.ones(len(maximal)),
              bounds=Bounds(0, 1), options={'time_limit': 300})
    print('integer cover', mi.fun, mi.status, flush=True)
    chosen = [j for j in range(len(maximal)) if mi.x is not None and mi.x[j] > 0.5]
    out = {'n_lines': len(lines), 'n_closed': len(closed), 'n_feas_tests': len(feas), 'ambiguous': [(str(a), list(b), c) for a, b, c in amb],
           'maximal_columns': [str(M) for M in maximal], 'maximal_sizes': sizes, 'frac_cover': r.fun,
           'dual': duals.tolist(), 'int_cover': mi.fun, 'int_cols': [str(maximal[j]) for j in chosen],
           'int_col_sizes': [bin(maximal[j]).count('1') for j in chosen],
           'int_col_gens': [[GENS[g][0] + str(g) for g in E_of(maximal[j])] for j in chosen]}
    json.dump(out, open('closed_sets_realanalogue.json', 'w'), indent=1)
    print('dual support', [(''.join(map(str, WORDS[k])), round(d, 4)) for k, d in enumerate(duals) if d > 1e-7])
    print('done %.0fs' % (time.time() - t0))
