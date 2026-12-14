"""Independent look at the numerical census in research/census_roots.csv.gz.

Part 1 recomputes the headline statistics straight from the saved table.

Part 2 re-tests a random sample of the candidates with a separate integrator that shares no
code with research/census.cpp. For each sampled row (K, g, p, n, g_right, p_right):
  * integrate the regular solution from the left axis with data (g, p, K) up to the first
    maximum of Q;
  * integrate the regular solution from the right axis with data (g_right, p_right, K) from
    one maximum of Q to the next until a section matches;
  * at the common section compare the scale-invariant quantities G, P and
    sqrt(Q) (log G, log P)', the last with opposite signs. A small mismatch means the two
    germs join into one smooth two-axis solution;
  * count sign changes of G''' along the joined profile and compare with the recorded order n.

The equations are, in a coordinate y with unit slope of Q at the axis (Lambda = -1, c = 1),
    Q'' = -2 + 6G,   (Q Z')' = H(Z),   Z = (log G, log P),
    H = (-2 + 2G + P/G,  2G - P/G + K/(G P^2)).
G''' is obtained without numerical differentiation from the first integral of
(Q^3 G'''/G)' = -10 Q^2 G'', namely
    Q^3 G'''/G = -10 Q^2 G' + 20 I,     I' = Q Q' G',   I(0) = 0.

Double precision (scipy DOP853), so this is a plausibility test of the candidates, not a
certificate. Candidates whose profile lingers near the unstable homogeneous solution are too
sensitive for it and are reported as unresolved. The test says nothing about roots the
census may have missed.

Run:  python3 census_check.py [sample size per order, default 12]   (needs numpy and scipy)
"""
import csv
import gzip
import pathlib
import random
import sys
from collections import Counter

import numpy as np
from scipy.integrate import solve_ivp

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
TABLE = ROOT / 'research' / 'census_roots.csv.gz'


def sources(Z, K):
    G, P = np.exp(Z[0]), np.exp(Z[1])
    L, J = P/G, K/(G*P*P)
    return G, L, J, np.array([-2 + 2*G + L, 2*G - L + J])


def rhs(y, s, K):
    """State s = (log G, log P, Q, Q', F1, F2, I) with F = Q Z'."""
    Q, Q1, F1, F2 = s[2], s[3], s[4], s[5]
    G, L, J, H = sources(s[0:2], K)
    return [F1/Q, F2/Q, Q1, -2 + 6*G, H[0], H[1], Q1*G*F1]


def w_of(s):
    """W = G'''/G from the state."""
    G = np.exp(s[0])
    return (-10*s[2]*G*s[4] + 20*s[6])/s[2]**3


def germ(g, p, K):
    """Second-order Taylor start of the regular solution at an axis."""
    Z0 = np.array([np.log(g), np.log(p)])
    G0, L, J, H0 = sources(Z0, K)
    C0 = -2 + 6*G0
    dH = np.array([2*G0*H0[0] + L*(H0[1] - H0[0]),
                   2*G0*H0[0] - L*(H0[1] - H0[0]) + J*(-H0[0] - 2*H0[1])])
    Z2 = (dH - C0*H0)/4
    C1 = 6*G0*H0[0]
    y0 = 1e-7/(1 + np.max(np.abs(H0)) + abs(C0))
    Z = Z0 + H0*y0 + Z2*y0**2
    Q = y0 + C0*y0**2/2 + C1*y0**3/6
    Q1 = 1 + C0*y0 + C1*y0**2/2
    F = H0*y0 + dH*y0**2/2
    # regular W: W(0) = -(10/3) G''(0), next coefficient from Q W' + 3 Q' W + 10 G'' = 0
    G2 = G0*(2*Z2[0] + H0[0]**2)                   # G''(0) = K/(2gp) - 2(1-g)(p-g)
    W0 = -10*G2/3
    W1 = -(3*C0*W0 + 10*G0*W0)/4
    W = W0 + W1*y0
    I = (Q**3*W + 10*Q*np.exp(Z[0])*F[0])/20       # chosen so that w_of(germ) = W
    return y0, np.concatenate([Z, [Q, Q1], F, [I]])


def mismatch(f, b):
    """Relative mismatch of two sections; the velocities must be opposite."""
    scale = np.array([f[0], f[1], 1 + abs(f[2]), 1 + abs(f[3])])
    return float(np.max(np.abs(np.array([f[0]-b[0], f[1]-b[1], f[2]+b[2], f[3]+b[3]]))/scale))


def shoot(g, p, K, target=None, max_legs=6):
    """Integrate the regular germ inward, one maximum of Q at a time.

    With target=None, stop at the first maximum of Q and return its section data.
    With a target section, keep going from maximum to maximum until one matches it.
    Returns (sections, sign pattern of G''' on each leg, best mismatch or None).
    A leg is abandoned if Q falls to a small fraction of its last maximum or G leaves (0, 1),
    which is what happens when the far axis is approached off the regular solution."""
    y0, s0 = germ(g, p, K)
    floor = [0.0]

    def at_max(y, s, K):
        return s[3]
    at_max.direction = -1
    at_max.terminal = True

    def near_axis(y, s, K):
        return s[2] - floor[0]
    near_axis.direction = -1
    near_axis.terminal = True

    def too_large(y, s, K):
        return s[0]                                   # log G = 0
    too_large.direction = 1
    too_large.terminal = True

    sections, w_signs, best = [], [], None
    y, s = y0, s0
    for _ in range(1 if target is None else max_legs):
        sol = solve_ivp(rhs, (y, y + 400.0), s, method='DOP853', args=(K,),
                        events=[at_max, near_axis, too_large], rtol=1e-12, atol=1e-18)
        if sol.status != 1 or len(sol.t_events[0]) == 0:
            break
        se = sol.y_events[0][0]
        states = np.column_stack([sol.y, se])
        w_signs.append(np.sign(w_of(states)))
        sq = np.sqrt(se[2])
        sections.append(np.array([np.exp(se[0]), np.exp(se[1]), se[4]/sq, se[5]/sq]))
        if target is not None:
            mis = mismatch(target, sections[-1])
            best = mis if best is None else min(best, mis)
            if mis < 1e-6:
                break
        floor[0] = 1e-3*se[2]
        ye = sol.t_events[0][0]
        # step just past the maximum before looking for the next one
        nxt = solve_ivp(rhs, (ye, ye*(1 + 1e-9) + 1e-12), se, method='DOP853', args=(K,),
                        rtol=1e-12, atol=1e-18)
        y, s = nxt.t[-1], nxt.y[:, -1]
    return sections, w_signs, best


def changes(sign_arrays):
    v = np.concatenate(sign_arrays)
    v = v[v != 0]
    return int(np.sum(v[1:] != v[:-1]))


def main():
    per_order = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    with gzip.open(TABLE, 'rt') as fh:
        rows = list(csv.DictReader(fh))

    # ---------------------------------------------------------------- part 1
    print('rows:', len(rows), '  accepted:', sum(r['accepted'] == '1' for r in rows))
    levels = sorted({float(r['K']) for r in rows})
    print('distinct K levels with a match:', len(levels), ' from', levels[0], 'to', levels[-1])
    by_order = Counter(int(r['n']) for r in rows)
    print('by order:', dict(sorted(by_order.items())))
    lines = Counter((r['K'], r['g'], r['n']) for r in rows)
    print('multiplicity per (K, g, n) line:', dict(Counter(lines.values())))
    d0 = [float(r['K'])/(2*float(r['g'])*float(r['p'])) - 2*(1 - float(r['g']))*(float(r['p']) - float(r['g']))
          for r in rows]
    print("smallest |G''(0)| among candidates (zero only on Kerr): %.3g" % min(abs(v) for v in d0))
    print('(K, n) pairs with matches:', len({(r['K'], r['n']) for r in rows}))
    gaps = np.diff(np.array(levels))
    print('largest gap between consecutive K levels with matches: %.4g of a K range of %.5g'
          % (np.max(gaps), 32/729))

    # ---------------------------------------------------------------- part 2
    rng = random.Random(3461)
    print()
    print('sample re-test (independent integrator, double precision)', flush=True)
    print('  n   K          g             p                 mismatch    nodes found / recorded')
    worst, bad, total, unresolved = 0.0, 0, 0, 0
    for n in sorted(by_order):
        pool = [r for r in rows if int(r['n']) == n]
        for r in rng.sample(pool, min(per_order, len(pool))):
            K, g, p = float(r['K']), float(r['g']), float(r['p'])
            gr, pr = float(r['g_right']), float(r['p_right'])
            total += 1
            fsec, fsign, _ = shoot(g, p, K)
            if not fsec:
                print('  %d   %-9g  %-12.6g  %-16.12g  unresolved: forward shot never turns back' % (n, K, g, p))
                unresolved += 1
                continue
            bsec, bsign, best = shoot(gr, pr, K, target=fsec[0])
            if best is None:
                print('  %d   %-9g  %-12.6g  %-16.12g  unresolved: backward shot never turns back' % (n, K, g, p))
                unresolved += 1
                continue
            # nodes: the forward leg, then the backward legs in reverse order and with reversed
            # sign (G''' is odd under reflection). The last backward leg ends at the match.
            back = [-a[::-1] for a in bsign][::-1]
            nodes = changes(fsign + back)
            ok = best < 1e-6 and nodes == n
            worst = max(worst, best)
            bad += (not ok)
            print('  %d   %-9g  %-12.6g  %-16.12g  %-10.2e  %d / %d %s' % (
                n, K, g, p, best, nodes, n, '' if ok else '  <-- check'), flush=True)
    print('sampled %d candidates: %d confirmed, %d flagged, %d unresolved; worst mismatch %.2e'
          % (total, total - bad - unresolved, bad, unresolved, worst))
    print('"unresolved" means the shot from the 16-digit axis data drifts onto a profile with G > 1/3')
    print('for good, so Q never turns over. These candidates pass close to the unstable homogeneous')
    print('solution and need more digits of p than a double holds (the table stores a correction')
    print('term for that reason); this test can neither confirm nor refute them.')


if __name__ == '__main__':
    main()
