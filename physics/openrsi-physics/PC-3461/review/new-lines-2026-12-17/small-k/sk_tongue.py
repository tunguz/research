"""Scan of the tongue at A_dbl for triple crossings of integer levels by rays from c(K) (floating point).

Rays from c(K) at angles theta0..theta1 (n values) are sampled and their decreasing runs of It resolved as
in sk_dip.py ('theta' mode). A dip is a local maximum hi followed (outward) by a local minimum lo of It. A dip
with lo < N < hi crosses the level N three times. Dips are followed from one angle to the next by position
(|u_hi - u_hi'| < 0.05); if the dip lies entirely above N at one angle and entirely below N at the next (or the
reverse), its extrema are continuous in theta and it straddles N at some angle in between (intermediate value
theorem applied to its minimum and maximum): also reported.
A dip is followed only if its position and both extreme values change little between the two angles
(|du| < 0.02, |d hi|, |d lo| < 0.03); the raw dips are saved next to OUT.txt (OUT.npy) and can be re-analysed
with:  python sk_tongue.py OUT.txt --analyze
Run: python sk_tongue.py OUT.txt K theta0,theta1,n [procs=2]
"""
import math
import pathlib
import sys
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import sk_dip as SD  # noqa: E402


def main():
    out = sys.argv[1]
    if sys.argv[2] == '--analyze':
        d = np.load(out.replace('.txt', '.npy'), allow_pickle=True).item()
        K, t0, t1, n, res = d['K'], d['t0'], d['t1'], d['n'], d['res']
    else:
        K = float(sys.argv[2]); t0, t1, n = sys.argv[3].split(',')
        procs = int(sys.argv[4]) if len(sys.argv) > 4 else 2
        ths = np.linspace(float(t0), float(t1), int(n))
        with Pool(procs) as pool:
            res = pool.map(SD.job, [(K, th, 'theta') for th in ths], chunksize=4)
        res = sorted(res, key=lambda r: r[0])
        np.save(out.replace('.txt', '.npy'), dict(K=K, t0=t0, t1=t1, n=n, res=res), allow_pickle=True)
    lines = ['K=%.0e: rays from c(K), theta in [%s, %s], %s rays; dips of It (local max hi at u_hi, then local min lo at u_lo)'
             % (K, t0, t1, n)]
    direct = []; swept = []; ndips = 0
    prev = None
    for th, dips in res:
        dips = dips or []
        ndips += len(dips)
        for hi, lo, uh, ul, integer, marg in dips:
            if integer is not None:
                direct.append((integer, th, hi, lo, uh))
        if prev is not None:
            for hi, lo, uh, ul, _, _ in dips:
                for phi, plo, puh, pul, _, _ in prev[1]:
                    if abs(uh - puh) < 0.02 and abs(hi - phi) < 0.03 and abs(lo - plo) < 0.03:
                        a_lo, a_hi = min(plo, lo), max(phi, hi)
                        for N in range(int(math.ceil(min(plo, lo))), int(math.floor(max(phi, hi))) + 1):
                            above_prev, below_prev = plo > N, phi < N
                            above_cur, below_cur = lo > N, hi < N
                            if (above_prev and below_cur) or (below_prev and above_cur):
                                swept.append((N, prev[0], th, (phi, plo), (hi, lo), uh))
        prev = (th, dips)
    lines.append('rays %d, dips resolved %d' % (len(res), ndips))
    lines.append('direct triple crossings (lo < N < hi on a sampled ray): %d' % len(direct))
    for N, th, hi, lo, uh in direct:
        lines.append('   level %d (order %d): theta=%.6f  hi=%.6f lo=%.6f  u=%.3f' % (N, N - 1, th, hi, lo, uh))
    lines.append('dips that cross a level between two consecutive sampled rays: %d' % len(swept))
    for N, ta, tb, a, b, uh in swept:
        lines.append('   level %d (order %d): theta in (%.6f, %.6f)  dip %s -> %s  u=%.3f' % (N, N - 1, ta, tb,
                     tuple(round(x, 5) for x in a), tuple(round(x, 5) for x in b), uh))
    levels = sorted({x[0] for x in direct} | {x[0] for x in swept})
    lines.append('levels crossed three times by some ray: %s' % levels)
    pathlib.Path(out).write_text('\n'.join(lines) + '\n')
    print('\n'.join(lines[:3] + lines[-1:]))


if __name__ == '__main__':
    main()
