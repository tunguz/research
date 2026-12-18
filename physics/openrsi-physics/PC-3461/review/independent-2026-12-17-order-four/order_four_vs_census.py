"""Test the order-four box list and the new a-priori bounds against the earlier census.

The notes research/detached/general/four_exhaust.md, four_localize.md and four_length.md state
bounds that every solution of order four or higher must satisfy, and a list of 87,645 boxes
of initial data (four_candidates.txt.gz) that must contain every order-four solution below the
top strip of the angular range, started from the end selected by a flux rule. The census in
research/census_roots.csv.gz holds 33,912 solutions found by a separate search. Any census
solution that breaks one of the statements would refute it.

For each census row this script joins the two axis germs with the integrator of the second
review pass (census_check.py, no code shared with the proofs or with the census), and reads
off the node count, the selected end, the normalized length and the proper length. The
quantities at an end with unit inward slope are
    g = G(0), p = P(0), D = K/(2gp), w = p + D, q = D/w, d = G''(0) = D - 2(1-g)(p-g).
The selected end is the one from which R = Q' - Q (log GP)' <= 0 at the maximum of
U = log(G^2 P). With left slope one, right slope k and length L, the normalization of the
notes is a = 1/(1+k), h = k/(1+k), l = L/(1+k).

Double precision, so this can refute a statement but cannot prove one. Rows whose two germs
do not join to 1e-6 are counted as unresolved and take no part in tests that need the profile.

Run:  python3 order_four_vs_census.py [processes, default 8]     (numpy and scipy)
"""
import csv
import gzip
import math
import pathlib
import sys
from collections import Counter, defaultdict
from multiprocessing import Pool

import numpy as np
from scipy.integrate import solve_ivp

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE.parent / 'independent-2026-12-14-followup'))
import census_check as C  # noqa: E402

GENERAL = ROOT / 'research' / 'detached' / 'general'
K4 = 45375/1048576                       # order-four resonance
STRIP = 743378625/17179869184            # K4 (1 - 1/16384): no stationary point above it
SUB = 6                                  # samples per solver step
HORIZON = 1e9                            # in units of the starting slope, which can be tiny


def end(g, p, K):
    D = K/(2*g*p)
    w = p + D
    return dict(g=g, p=p, D=D, w=w, q=D/w, d=D - 2*(1 - g)*(p - g))


def upper_root(K):
    """m in (1/3, 1/2) with 8 m^3 (1-m)^2 (1-2m) = K."""
    lo, hi = 1/3, 1/2
    for _ in range(80):
        m = (lo + hi)/2
        lo, hi = (m, hi) if 8*m**3*(1 - m)**2*(1 - 2*m) > K else (lo, m)
    return (lo + hi)/2


# ----------------------------------------------------------------------------- integration
def rhs(y, s, K):
    # last entry: proper distance. A trial step may overshoot the far axis before an event stops it.
    return C.rhs(y, s, K) + [1/math.sqrt(s[2]) if s[2] > 0 else 0.0]


def legs(g, p, K, max_legs=6):
    """Integrate the regular germ inward from one maximum of Q to the next.

    Each leg records its closing section, the proper distance and coordinate reached, fine
    samples of (proper distance, Q'/sqrt Q, sign of G''') and every maximum of U on it."""
    y0, s0 = C.germ(g, p, K)
    s = np.concatenate([s0, [2*math.sqrt(s0[2])]])
    floor = [0.0]

    def at_max(y, s, K):
        return s[3]
    at_max.direction, at_max.terminal = -1, True

    def near_axis(y, s, K):
        return s[2] - floor[0]
    near_axis.direction, near_axis.terminal = -1, True

    def too_large(y, s, K):
        return s[0]
    too_large.direction, too_large.terminal = 1, True

    def u_max(y, s, K):
        return 2*s[4] + s[5]                              # Q U'
    u_max.direction = -1

    out, y = [], y0
    for _ in range(max_legs):
        sol = solve_ivp(rhs, (y, y + HORIZON), s, method='DOP853', args=(K,), dense_output=True,
                        events=[at_max, near_axis, too_large, u_max], rtol=1e-12, atol=1e-18)
        if sol.status != 1 or len(sol.t_events[0]) == 0:
            break
        ye, se = sol.t_events[0][0], sol.y_events[0][0]
        t = np.concatenate([np.linspace(a, b, SUB, endpoint=False) for a, b in zip(sol.t[:-1], sol.t[1:])]
                           + [[ye]])
        st = sol.sol(t)
        sq = math.sqrt(se[2])
        out.append(dict(
            sec=np.array([math.exp(se[0]), math.exp(se[1]), se[4]/sq, se[5]/sq]),
            y=ye, Q=se[2], S=se[7],
            samples=(st[7], st[3]/np.sqrt(st[2]), np.sign(C.w_of(st))),
            umax=[(2*e[0] + e[1], e[3] - e[4] - e[5]) for e in sol.y_events[3]]))
        floor[0] = 1e-3*se[2]
        nxt = solve_ivp(rhs, (ye, ye*(1 + 1e-9) + 1e-12), se, method='DOP853', args=(K,),
                        rtol=1e-12, atol=1e-18)
        y, s = nxt.t[-1], nxt.y[:, -1]
    return out


def profile(row):
    """Join the two germs of a census row and return the quantities the tests need."""
    K, n = float(row['K']), int(row['n'])
    L, R = end(float(row['g']), float(row['p']), K), end(float(row['g_right']), float(row['p_right']), K)
    res = dict(K=K, n=n, L=L, R=R, ok=False)
    fl, bl = legs(L['g'], L['p'], K), legs(R['g'], R['p'], K)
    pairs = [(C.mismatch(f['sec'], b['sec']), i, j) for i, f in enumerate(fl) for j, b in enumerate(bl)]
    if not pairs or min(pairs)[0] > 1e-6:
        return res
    mis, i, j = min(pairs)
    fl, bl = fl[:i + 1], bl[:j + 1]
    f, b = fl[-1], bl[-1]
    k = math.sqrt(f['Q']/b['Q'])                           # right slope in left units
    length, proper = f['y'] + k*b['y'], f['S'] + b['S']
    signs = [x['samples'][2] for x in fl] + [-x['samples'][2][::-1] for x in bl][::-1]
    # maximum of U: interior candidates from both sides, or an axis where U already decreases
    cand = [(u, 'L' if r <= 0 else 'R', abs(r)) for x in fl for u, r in x['umax']]
    cand += [(u, 'R' if r <= 0 else 'L', abs(r)) for x in bl for u, r in x['umax']]
    for e, other in ((L, 'R'), (R, 'L')):
        if -4 + 6*e['g'] + e['p']/e['g'] + K/(e['g']*e['p']**2) <= 0:
            cand.append((2*math.log(e['g']) + math.log(e['p']), other, 1.0))
    if not cand:
        return res
    top = max(cand)
    # the section is seen from both sides, so drop duplicates of the top candidate
    distinct = sum(1 for c in cand if abs(c[0] - top[0]) > 1e-9) + 1
    # Q'/sqrt Q at proper distance >= 4 from the selected end, in its own orientation
    s = np.concatenate([x['samples'][0] for x in fl] + [proper - x['samples'][0] for x in bl])
    r = np.concatenate([x['samples'][1] for x in fl] + [-x['samples'][1] for x in bl])
    if top[1] == 'R':
        s, r = proper - s, -r
    late = r[s >= 4]
    res.update(ok=True, mismatch=mis, nodes=C.changes(signs), sel=top[1], tie=top[2] < 1e-9,
               umaxima=distinct, k=k, l=length/(1 + k), a=1/(1 + k), h=k/(1 + k), proper=proper,
               rlate=float(late.max()) if len(late) else None)
    return res


# ----------------------------------------------------------------------------- the box list
def load_boxes():
    by_square = defaultdict(list)
    with gzip.open(GENERAL / 'four_candidates.txt.gz', 'rt') as fh:
        assert next(fh).split() == 'square alpha11 beta11 g38 rg38 q38 rq38 z38 rz38'.split()
        for idx, line in enumerate(fh):
            v = [int(x) for x in line.split()]
            by_square[v[0]].append([idx] + v[1:])
    return {m: np.array(v, dtype=float) for m, v in by_square.items()}


def box_of(e, boxes, tol=1e-12):
    """Index of a box containing the end, else None. w = z + alpha (g-gc) + beta (q-qc)."""
    unit = 2.0**38
    for i in {int(math.floor(128*e['g'])), int(math.ceil(128*e['g'])) - 1}:
        for j in {int(math.floor(128*e['q'])), int(math.ceil(128*e['q'])) - 1}:
            b = boxes.get(128*i + j)
            if b is None:
                continue
            z = e['w'] - b[:, 1]/2048*(e['g'] - (i + .5)/128) - b[:, 2]/2048*(e['q'] - (j + .5)/128)
            inside = ((np.abs(e['g']*unit - b[:, 3]) <= b[:, 4] + tol*unit)
                      & (np.abs(e['q']*unit - b[:, 5]) <= b[:, 6] + tol*unit)
                      & (np.abs(z*unit - b[:, 7]) <= b[:, 8] + tol*unit))
            if inside.any():
                return int(b[np.argmax(inside), 0])
    return None


# ----------------------------------------------------------------------------- statements
def prism(e, K):                         # four_exhaust.md (1), every order >= 4, selected end
    x = 2*e['q']*(1 - e['q'])*e['w']**2
    return (e['g'] < 9/16 and 1/128 < e['q'] < 255/256 and e['w'] > 9/32
            and 5/8 < e['g'] + e['w'] < 17/8 and 1/32 < x < 1/2)


def lower(e, K):                         # four_exhaust.md (2), order >= 4 and K <= 1/128
    return 1/8 < e['q'] < 61/64 and 11/16 < e['w'] < 15/16 and 3/32 < K/e['g'] < 3/8


def two_end(e, K, m):                    # four_localize.md (1), every order, either end
    t = e['w']/(1 - e['g'])**2
    ok = 5/8 < t < 41/16 if e['g'] <= 3/4 else e['w'] < max(1/8, 41/16*(1 - e['g'])**2)
    if e['d'] > 0:
        return ok and e['w'] < 25/16 and e['p'] < 2*m*(1 - m)
    return ok and e['g'] < m and e['D'] < 17/32


def k_aff(l, h):                        # structural_slope.md: Kerr at the same slopes and length
    m, q = (2 - 1/l)/6, (1 - 2*h)/(2*l)
    return 8*m*(m*m - q*q)*(1 - 2*m)*((1 - m)**2 - q*q)


def report(name, tested, bad, note=''):
    print('%-74s tested %6d   violations %d %s' % (name, tested, len(bad), note))
    for b in bad[:5]:
        print('      ', b)
    return len(bad)


def main():
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    with gzip.open(C.TABLE, 'rt') as fh:
        rows = list(csv.DictReader(fh))
    boxes = load_boxes()
    nbox = sum(len(v) for v in boxes.values())
    print('census rows %d, boxes %d in %d squares' % (len(rows), nbox, len(boxes)))
    total = 0

    # statements that need no integration
    bad, mixed = [], 0
    for r in rows:
        K = float(r['K'])
        m = upper_root(K)
        L, R = end(float(r['g']), float(r['p']), K), end(float(r['g_right']), float(r['p_right']), K)
        bad += [(r['n'], K, e['g'], e['p']) for e in (L, R) if not two_end(e, K, m)]
        mixed += r['n'] == '4' and L['d']*R['d'] < 0
    total += report('two-end enclosure, every order, both ends', 2*len(rows), bad)
    n4 = sum(r['n'] == '4' for r in rows)
    print('order four: the two ends have opposite signs of d on %d of %d rows' % (mixed, n4))

    with Pool(procs) as pool:
        prof = pool.map(profile, rows, chunksize=16)
    good = [x for x in prof if x['ok'] and x['nodes'] == x['n']]
    print('\nprofiles joined with the recorded node count: %d of %d  (unjoined %d, other node count %d)'
          % (len(good), len(prof), sum(not x['ok'] for x in prof),
             sum(x['ok'] and x['nodes'] != x['n'] for x in prof)))
    print('by order:', dict(sorted(Counter(x['n'] for x in good).items())))
    print('worst mismatch %.1e; rows with more than one maximum of U: %d; ties in the selection: %d'
          % (max(x['mismatch'] for x in good), sum(x['umaxima'] > 1 for x in good),
             sum(x['tie'] for x in good)))
    sel = lambda x: x[x['sel']]                                             # noqa: E731
    oth = lambda x: x['R' if x['sel'] == 'L' else 'L']                      # noqa: E731
    high = [x for x in good if x['n'] >= 4]
    four = [x for x in good if x['n'] == 4]

    print()
    ratio = lambda x: k_aff(x['l'], x['h'])/x['K']                           # noqa: E731
    total += report('K below the Kerr value at the same slopes and length, every order', len(good),
                    [(x['n'], x['K'], x['l'], x['h']) for x in good if ratio(x) <= 1],
                    '  smallest ratio %.10f' % min(ratio(x) for x in good))
    total += report('selected-end bounds (1), order >= 4', len(high),
                    [(x['n'], x['K'], sel(x)['g'], sel(x)['p']) for x in high if not prism(sel(x), x['K'])])
    low = [x for x in high if x['K'] <= 1/128]
    total += report('selected-end bounds (2), order >= 4 and K <= 1/128', len(low),
                    [(x['n'], x['K'], sel(x)['g'], sel(x)['p']) for x in low if not lower(sel(x), x['K'])])
    total += report('2K < g < 32K and p, D > 1/136 at the selected end, order >= 4', len(high),
                    [(x['n'], x['K'], sel(x)['g']) for x in high
                     if not (2*x['K'] < sel(x)['g'] < 32*x['K'] and min(sel(x)['p'], sel(x)['D']) > 1/136)])
    margin = lambda x: x['l'] - 1.5 - (x['a'] - x['h'])**2/4               # noqa: E731
    total += report('normalized length > 3/2 + (a-h)^2/4, order >= 4', len(high),
                    [(x['n'], x['K'], x['l'], x['a']) for x in high if margin(x) <= 0],
                    '  smallest margin %.4f' % min(margin(x) for x in high))
    below = [x for x in four if x['K'] < STRIP]
    hit = [box_of(sel(x), boxes) for x in below]
    total += report('order four below the strip: selected end in a listed box', len(below),
                    [(x['K'], sel(x)['g'], sel(x)['q'], sel(x)['w']) for x, b in zip(below, hit) if b is None])
    late = [x for x in four if x['rlate'] is not None]
    total += report("order four: Q'/sqrt Q <= 401/200 beyond proper distance 4", len(late),
                    [(x['K'], x['rlate']) for x in late if x['rlate'] > 401/200],
                    '  largest %.5f' % max(x['rlate'] for x in late))
    slope = lambda x: (x['a'], x['h']) if x['sel'] == 'L' else (x['h'], x['a'])   # noqa: E731
    limit = lambda x: min(74 + math.log(slope(x)[0]/slope(x)[1]),               # noqa: E731
                          196 + 10.5*math.log(169/(32*x['K'])))
    total += report('order four: proper length below both time bounds', len(four),
                    [(x['K'], x['proper'], limit(x)) for x in four if x['proper'] >= limit(x)],
                    '  largest length %.2f, smallest slack %.1f'
                    % (max(x['proper'] for x in four), min(limit(x) - x['proper'] for x in four)))
    mid = [x for x in four if x['K'] > 3/4096]
    total += report('order four, K > 3/4096: proper length below 290', len(mid),
                    [(x['K'], x['proper']) for x in mid if x['proper'] >= 290])

    # how much the statements and the list discriminate
    print('\nwhat the same tests say about other solutions')
    for n in sorted({x['n'] for x in good}):
        grp = [x for x in good if x['n'] == n]
        inbox = sum(box_of(sel(x), boxes) is not None for x in grp)
        print('  order %d: %5d rows; selected end in a listed box %5d; bounds (1) hold %5d; '
              'length bound holds %5d' % (n, len(grp), inbox, sum(prism(sel(x), x['K']) for x in grp),
                                          sum(margin(x) > 0 for x in grp)))
    both = sum(box_of(oth(x), boxes) is not None for x in below)
    used = {b for b in hit if b is not None}
    face = {int(v[0]) for b in boxes.values() for v in b if v[3] - v[4] == 0}
    print('order four: the other end also lies in a listed box on %d of %d rows' % (both, len(below)))
    print('distinct boxes holding a census solution: %d of %d; of the %d boxes on the face g = 0: %d'
          % (len(used), nbox, len(face), len(used & face)))
    print('order-four rows by K: %d with K <= 3/4096, of which %d have the selected end in a face box'
          % (sum(x['K'] <= 3/4096 for x in below),
             sum(b in face for x, b in zip(below, hit) if x['K'] <= 3/4096)))
    # four_patch.md certifies one graph of solutions over g in [5/32, 9/32], 0 < K <= 8/4096, with g
    # taken at the end where the third derivative of G is negative (d > 0). Its other three regions
    # are thin strips that contain no census level or ray. Count the rows that could lie on it.
    pos = lambda x: x['L'] if x['L']['d'] > 0 else x['R']                     # noqa: E731
    patch = [x for x in below if x['K'] <= 8/4096 and 5/32 <= pos(x)['g'] <= 9/32]
    print('order-four rows in the range of the certified graph: %d of %d (%d rows have K <= 8/4096)'
          % (len(patch), len(below), sum(x['K'] <= 8/4096 for x in below)))
    print('\ntotal violations: %d' % total)


if __name__ == '__main__':
    main()
