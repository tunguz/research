#!/usr/bin/env python3
"""Fixed-state law test (my own realizer myreal.py): least residual at fixed Schmidt states as the
conditioning edge h = s3 moves toward 0, for selected numerical cores.
  corner cores ('triangle+2m'): states P10(h) = (1, 1-h, h)   [on the excluded triangle edge, its closure]
                                plus the interior point (1, 1-h+delta, h), delta = 1e-3
  '2m' cores                  : states (1, s2_reported, h)
  '2m+g1=g2' cores            : states (1, 1, h)
f(h) = c h^e is fitted from consecutive h; claim: e = 6 (c = 2) or e = 8 (c = 2).
"""
import json, math, os, sys, time
import numpy as np
import myreal as M

ST = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/state/cegar5x8/results/state.json'


def minres(Pc, ce, s2, s3, starts, seed0, nfev=2000, polish=2, pn=20000):
    pb = M.Prob(Pc, ce, 'fixed', 13, (s2, s3))
    res = []
    for k in range(starts):
        c, z = pb.solve(seed0 + k, nfev)
        res.append((c if np.isfinite(c) else np.inf, z))
    res.sort(key=lambda r: r[0])
    best = res[0][0]
    for c, z in res[:polish]:
        c2, _ = pb.solve(z0=z, nfev=pn)
        if np.isfinite(c2) and c2 < best:
            best = c2
    return best


def main():
    cores = [int(x) for x in sys.argv[1].split(',')]
    outp = sys.argv[2]
    starts = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    st = json.load(open(ST))
    info = st['core_info']
    out = json.load(open(outp)) if os.path.exists(outp) else {}
    hs = [1 / 26, 1 / 52, 1 / 104]
    t0 = time.time()
    for k in cores:
        if str(k) in out:
            continue
        ce, Pc, _ = M.compress([tuple(map(tuple, e)) for e in st['cores'][k]])
        act = '+'.join(info[k].get('active') or [])
        s2r = info[k]['state'][1]
        rows = []
        for h in hs:
            if act == 'triangle+2m':
                pts = {'P10': (1 - h, h)}
            elif act == '2m+g1=g2':
                pts = {'P11': (1.0, h)}
            else:
                pts = {'s2rep': (s2r, h)}
            row = {'h': h}
            for name, (a, b) in pts.items():
                f = minres(Pc, ce, a, b, starts, 100 * k + int(1 / h))
                row[name] = f
                row[name + '_c6'] = f / h ** 6
                row[name + '_c8'] = f / h ** 8
            rows.append(row)
        key = [kk for kk in rows[0] if kk != 'h' and not kk.endswith(('_c6', '_c8'))]
        slopes = {}
        for name in key:
            fs = [r[name] for r in rows]
            slopes[name] = [math.log(fs[i + 1] / fs[i]) / math.log(hs[i + 1] / hs[i]) if fs[i] > 0 and fs[i + 1] > 0
                            else None for i in range(len(hs) - 1)]
        rep = info[k]['residual2']
        out[str(k)] = {'active': act, 'reported_residual2': rep, 'reported_e26': math.log(rep / 2) / math.log(1 / 26),
                       'rows': rows, 'local_exponents': slopes}
        json.dump(out, open(outp + '.tmp', 'w'), indent=1)
        os.replace(outp + '.tmp', outp)
        print(f'[{time.time()-t0:5.0f}s] core {k} ({act}) rep {rep:.3e} e26={out[str(k)]["reported_e26"]:.2f}: '
              + ' | '.join(f'{n}: f={[f"{r[n]:.2e}" for r in rows]} slopes={[None if s is None else round(s, 2) for s in slopes[n]]}'
                           for n in key), flush=True)


if __name__ == '__main__':
    main()
