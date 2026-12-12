#!/usr/bin/env python3
"""Top-level exact check (standard library only) that the certified pieces
cover every admissible marginal G of the seven-basis Fourier configuration.

Pieces (all intersected with the exact single-word-cut polytope W', which
contains W):
  BALL : ||3G - I||_F <= RB                                  (verify_bp.py)
  RIM  : G33 <= A and Re(conj(z) G_j3) >= C, all z in mu_6, j in {1,2}
         (12 certificates, images of one under the symmetry group)
  UCORE: G33 >= A and Re(conj(z) G_j3) <= C2 for all z, j     (verify_piece.py)
  URIM : G33 >= A and Re(conj(z) G_j3) >= C2, all z, j        (12 certificates)
Covering lemma (uses only the structured cuts, checked by verify_cuts.py):
  on W, G33 - G11 >= |G12| and G33 - G22 >= |G12|.  If G33 <= A = 1/3 + d and
  Re(conj(z) G_j3) < C for all z, j, then |G_j3| < 2C/sqrt3 and
  ||3G - I||_F^2 < (189/2) d^2 + 48 C^2  (diagonal part <= 54 d^2, |G12| <= 3d/2),
  which is <= RB^2 by exact arithmetic below; so G lies in BALL.
Usage: python3 verify_cover.py COVER.json   (lists the certificate files and A, C, C2, RB)
"""
import json
import subprocess
import sys
from fractions import Fraction

SIX = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]


def conj(x):
    return (x[0] - x[1], -x[1])


def hs(j, z, diagval, offval, sign):
    """integer half-space matrix: diag = diagval, X[j][2] = sign*offval*z, X[2][j] = conj."""
    X = [[(0, 0)] * 3 for _ in range(3)]
    for i in range(3):
        X[i][i] = (diagval, 0)
    X[j][2] = (sign * offval * z[0], sign * offval * z[1])
    cz = conj(z)
    X[2][j] = (sign * offval * cz[0], sign * offval * cz[1])
    return X


def canon(M):
    return json.dumps([[list(M[i][j]) for j in range(3)] for i in range(3)])


def run(args):
    r = subprocess.run(['python3', '-B'] + args, capture_output=True, text=True)
    out = r.stdout.strip().splitlines()
    return json.loads(out[-1]) if out else {'verdict': 'FAIL', 'stderr': r.stderr[-500:]}


def main():
    assert __debug__
    cov = json.load(open(sys.argv[1]))
    A = Fraction(cov['A'])
    C = Fraction(cov['C'])
    RB = Fraction(cov['RB'])
    d = A - Fraction(1, 3)
    report = {}
    # covering inequality
    lhs = Fraction(189, 2) * d * d + 48 * C * C
    report['lemma_inequality'] = {'lhs': str(lhs), 'RB^2': str(RB * RB), 'ok': lhs <= RB * RB and d > 0}
    # structured cuts / lemma
    r = run(['verify_cuts.py', cov['cuts'], cov['ball']])
    report['cuts'] = r
    ok = r.get('verdict') == 'OK' and r.get('lemma_G33_minus_Gii_ge_abs_G12') is True
    # ball
    r = run(['verify_bp.py', cov['ball']])
    report['ball'] = {k: r.get(k) for k in ('verdict', 'radius', 'cap', 'total_weight')}
    ball_cert = json.load(open(cov['ball']))
    rn2, rd2 = ball_cert['radius_squared']
    ok = ok and r.get('verdict') == 'OK' and Fraction(rn2, rd2) == RB * RB
    # rims: expected half-space sets
    a_num, a_den = A.numerator, A.denominator
    lo = [[(a_num, 0), (0, 0), (0, 0)], [(0, 0), (a_num, 0), (0, 0)], [(0, 0), (0, 0), (a_num - a_den, 0)]]
    up = [[(-a_num, 0), (0, 0), (0, 0)], [(0, 0), (-a_num, 0), (0, 0)], [(0, 0), (0, 0), (a_den - a_num, 0)]]

    def scaled_rim(c, j, z):
        # X = -c I + (z E_j3 + conj z E_3j)/2 scaled by 2*den(c): Tr(XG) = 2den(Re(conj z G_j3) - c)
        s = 2 * c.denominator
        return hs(j, z, -c.numerator * 2, c.denominator, 1)

    def scaled_core(c, j, z):
        return hs(j, z, c.numerator * 2, c.denominator, -1)

    for key, low, cc, extra_fn in (('rim', True, C, scaled_rim), ('urim', False, Fraction(cov['C2']), scaled_rim)):
        expected = {(j, z): {canon(lo if low else up), canon(extra_fn(cc, j, z))} for j in (0, 1) for z in SIX}
        got = set()
        for f in cov[key]:
            r = run(['verify_piece.py', f])
            cert = json.load(open(f))
            exs = {canon([[tuple(x) for x in row] for row in X]) for X in cert['extra']}
            match = [k for k, v in expected.items() if v == exs]
            good = r.get('verdict') == 'OK' and len(match) == 1
            ok = ok and good
            if match:
                got.add(match[0])
            report.setdefault(key, []).append({'file': f, 'verdict': r.get('verdict'), 'cap': r.get('cap'),
                                               'total': r.get('total_weight'), 'halfspace_match': bool(match)})
        report[key + '_all_12_present'] = got == set(expected)
        ok = ok and got == set(expected)
    # upper core
    c2 = Fraction(cov['C2'])
    exp_core = {canon(up)} | {canon(scaled_core(c2, j, z)) for j in (0, 1) for z in SIX}
    r = run(['verify_piece.py', cov['ucore']])
    cert = json.load(open(cov['ucore']))
    exs = {canon([[tuple(x) for x in row] for row in X]) for X in cert['extra']}
    report['ucore'] = {'verdict': r.get('verdict'), 'cap': r.get('cap'), 'halfspaces_match': exs == exp_core}
    ok = ok and r.get('verdict') == 'OK' and exs == exp_core and report['lemma_inequality']['ok']
    report['verdict'] = 'OK' if ok else 'FAIL'
    report['conclusion'] = ('every admissible marginal lies in a certified piece: no game with <= 6 Bob inputs '
                            'for any shared state (7x6 excluded for this Alice configuration)') if ok else 'incomplete'
    print(json.dumps(report, indent=1))


if __name__ == '__main__':
    main()
