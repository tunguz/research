"""Do the new connectivity proofs agree with solutions that are already known?

The proofs in ORDER_ZERO_CONNECTIVITY.md and research/detached/ rest on interval computations that
exclude large regions of parameter space. Each exclusion is a statement that no two-axis solution
has data in that region. Here every such statement that can be read off a table is tested against
the 33,912 solutions of the earlier numerical census (research/census_roots.csv.gz). One genuine
solution inside an excluded region would refute the corresponding certificate.

For each tested statement the rows that come closest to violating it are re-integrated from both
axes with the integrator of ../independent-2026-12-14-followup/census_check.py, which shares no code
with the census or with the interval programs. A re-integrated row counts as confirmed if the two
germs match to 1e-6 and the number of sign changes of G''' equals the recorded order.

Conventions (Lambda = -1, c = 1, unit inward slope of Q at the axis in use):
    g = G(0), p = P(0), D = K/(2 g p), w = p + D, q = D/w, G''(0) = D - 2(1-g)(p-g),
    inward W = G'''/G has the sign of -G''(0).

Run:  python3 -B claims_vs_census.py      (needs numpy and scipy; a few minutes)
"""
import csv
import gzip
import pathlib
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Fr

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'independent-2026-12-14-followup'))
import census_check as C  # noqa: E402

TABLE = HERE.parent.parent / 'research' / 'census_roots.csv.gz'


def K_seed(n):
    ell = n + 3
    b = Fr(10, 3*ell*(ell + 1) - 8)
    m = (1 - b)/3
    return 8*m**3*(1 - m)**2*(1 - 2*m)


M1 = 0.03849163513575257
M3 = 0.04276568038184674


class End:
    def __init__(self, K, g, p):
        self.K, self.g, self.p = K, g, p
        self.D = K/(2*g*p)
        self.w = p + self.D
        self.q = self.D/self.w
        self.d0 = self.D - 2*(1 - g)*(p - g)
        self.sign = -1 if self.d0 > 0 else 1          # sign of inward W


def recheck(row):
    """Independent two-sided integration. Returns 'confirmed', 'flagged' or 'unresolved'."""
    K, g, p = float(row['K']), float(row['g']), float(row['p'])
    gr, pr, n = float(row['g_right']), float(row['p_right']), int(row['n'])
    fsec, fsign, _ = C.shoot(g, p, K)
    if not fsec:
        return 'unresolved'
    bsec, bsign, best = C.shoot(gr, pr, K, target=fsec[0])
    if best is None:
        return 'unresolved'
    back = [-a[::-1] for a in bsign][::-1]
    return 'confirmed' if best < 1e-6 and C.changes(fsign + back) == n else 'flagged'


def report(name, tested, violations, closest):
    """closest: list of (margin, row); the five smallest margins are re-integrated."""
    closest = sorted(closest, key=lambda t: t[0])[:5]
    verdicts = Counter(recheck(r) for _, r in closest)
    margin = ('%.3g' % closest[0][0]) if closest else 'n/a'
    print('%-74s tested %6d  violations %d  smallest margin %-9s re-integrated: %s'
          % (name, tested, violations, margin, dict(verdicts)), flush=True)
    return violations


def main():
    with gzip.open(TABLE, 'rt') as fh:
        rows = list(csv.DictReader(fh))
    print('census rows:', len(rows))
    data = []
    for r in rows:
        K, n = float(r['K']), int(r['n'])
        data.append((r, K, n, End(K, float(r['g']), float(r['p'])),
                     End(K, float(r['g_right']), float(r['p_right']))))
    total = 0

    print('\n--- angular levels at which each order and sign may occur')
    top = {0: float(K_seed(0)), 1: M1, 2: float(K_seed(2)), 3: M3}
    for n in range(4):
        sub = [d for d in data if d[2] == n]
        v = [d for d in sub if d[1] >= top[n] if n % 2 == 0] + [d for d in sub if d[1] > top[n] if n % 2]
        total += report('order %d: no profile at K %s %.12f' % (n, '>=' if n % 2 == 0 else '>', top[n]),
                        len(sub), len(v), [(top[n] - d[1], d[0]) for d in sub])
    for n in (1, 3):
        kn = float(K_seed(n))
        sub = [d for d in data if d[2] == n and d[1] >= kn]
        v = [d for d in sub if d[3].sign > 0]
        total += report('order %d: only the negative sign at K >= K_%d = %.12f' % (n, n, kn),
                        len(sub), len(v), [(d[1] - kn, d[0]) for d in sub])

    print('\n--- signs of inward W at the two axes')
    for n in range(4):
        sub = [d for d in data if d[2] == n]
        want = -1 if n % 2 == 0 else 1
        v = [d for d in sub if d[3].sign*d[4].sign != want]
        total += report('order %d: inward signs at the two axes %s' % (n, 'differ' if want < 0 else 'agree'),
                        len(sub), len(v), [(min(abs(d[3].d0), abs(d[4].d0)), d[0]) for d in sub])

    print('\n--- one circle per level: every occupied line of fixed g meets it in two points per sign pair')
    for n in range(4):
        lines = defaultdict(list)
        for d in data:
            if d[2] == n:
                lines[(d[0]['K'], d[0]['g'])].append(d)
        counts = Counter(len(v) for v in lines.values())
        print('order %d: points per occupied (K, g) line: %s' % (n, dict(sorted(counts.items()))))
        total += sum(c for k, c in counts.items() if k % 2)

    print('\n--- order zero, end with inward W > 0 (ORDER_ZERO_CONNECTIVITY.md, section 1 and case 3)')
    ends = [(d, e) for d in data if d[2] == 0 for e in (d[3], d[4]) if e.sign > 0]
    v = [x for x in ends if not (x[1].p > x[1].g and x[1].D < 2*x[1].p and x[1].g < 0.5
                                  and x[1].q < 2/3 and x[1].w < 16)]
    total += report('p > g, D < 2p, g < 1/2, q < 2/3, w < 16', len(ends), len(v),
                    [(min(0.5 - e.g, 2/3 - e.q, e.p - e.g), d[0]) for d, e in ends])
    box = [(d, e) for d, e in ends if 128*e.g < 1 and 44 < 128*e.q < 58]
    v = [x for x in box if not 24/32 < x[1].w < 27/32]
    total += report('if 128g < 1 and 44 < 128q < 58 then 24/32 < w < 27/32', len(box), len(v),
                    [(min(e.w - 24/32, 27/32 - e.w), d[0]) for d, e in box])
    wide = [(d, e) for d, e in ends if 128*e.g < 1 and 44 < 128*e.q < 62]
    v = [x for x in wide if not 24/32 < x[1].w < 27/32]
    total += report('the same exclusion on the wider strip 44 < 128q < 62', len(wide), len(v),
                    [(min(e.w - 24/32, 27/32 - e.w), d[0]) for d, e in wide])

    print('\n--- order one, positive sign (positive_orders/README.md, section 5)')
    ends = [(d, e) for d in data if d[2] == 1 and d[3].sign > 0 for e in (d[3], d[4])]
    v = [x for x in ends if not (x[1].p > x[1].g and x[1].D < 2*x[1].p and x[1].g < 0.5 and x[1].q < 2/3)]
    total += report('at either end p > g, D < 2p, g < 1/2, q < 2/3', len(ends), len(v),
                    [(min(0.5 - e.g, 2/3 - e.q), d[0]) for d, e in ends])

    print('\n--- order two, end with inward W > 0 (order_two/README.md, last four subregions)')
    ends = [(d, e) for d in data if d[2] == 2 for e in (d[3], d[4]) if e.sign > 0]
    box = [(d, e) for d, e in ends if e.g < 1/4096 and 50 <= 128*e.q <= 54]
    v = [x for x in box if not x[1].K/x[1].g < 10/29]
    total += report('if g < 1/4096 and 50 <= 128q <= 54 then K/g < 10/29', len(box), len(v),
                    [(10/29 - e.K/e.g, d[0]) for d, e in box])

    print('\n--- order three, 0 < K <= 1/128 (order_three/README.md, scope and quantitative bounds)')

    def ok3(e):
        return (8*e.K/3 < e.g < 32*e.K/3 and 128*e.g < 9 and 26 < 128*e.q < 124
                and 11/16 < e.w < 15/16)

    def gap3(e):
        return min(e.g/(8*e.K/3) - 1, 1 - e.g/(32*e.K/3), (9 - 128*e.g)/9, (128*e.q - 26)/26,
                   (124 - 128*e.q)/124, (e.w - 11/16), (15/16 - e.w))
    sub = [d for d in data if d[2] == 3 and d[1] <= 1/128]
    v = [d for d in sub if not (ok3(d[3]) or ok3(d[4]))]
    both = sum(ok3(d[3]) and ok3(d[4]) for d in sub)
    total += report('some end has 8K/3 < g < 32K/3, 128g < 9, 26 < 128q < 124, 11/16 < w < 15/16',
                    len(sub), len(v), [(max(gap3(d[3]), gap3(d[4])), d[0]) for d in sub])
    print('    (both ends satisfy the bounds on %d of the %d profiles; the proof needs one)' % (both, len(sub)))
    sub = [d for d in data if d[2] == 3 and d[1] <= 1/512]
    v = [d for d in sub if not any(43 < 128*e.q < 118 for e in (d[3], d[4]))]
    total += report('for K <= 1/512 some end has 43 < 128q < 118', len(sub), len(v),
                    [(max(min(128*e.q - 43, 118 - 128*e.q) for e in (d[3], d[4])), d[0]) for d in sub])

    print('\nstatements violated by a census solution: %d' % total)


if __name__ == '__main__':
    main()
