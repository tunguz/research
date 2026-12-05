"""Symmetric periodic orbits circling the R-symmetric separatrix loop, their residues, and the period of
their 120-degree-rotated copies (which live in the loops used by the certificate)."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
SEARCH = HERE.parent / 'hh30-search'
sys.path.insert(0, str(HERE)); sys.path.insert(0, str(SEARCH / 'search'))
import sys, json, time
from multiprocessing import Pool
from lib import *

def setup(E):
    Ly = Layer(E)
    z = Ly.U + mp.mpf('1e-9') * Ly.u; n = 0
    while True:
        z2 = Ly.H(z, 2); n += 1
        if z[1] > 0 and z2[1] < 0 and abs(z2[0] - Ly.U[0]) > 0.02: break
        z = z2
    n -= 1
    ts = secant(lambda t: Ly.Wu(t, 1, n)[1], mp.mpf('0.3'), mp.mpf('0.6'))
    ystar = Ly.Wu(ts, 1, n)[0]
    # calibrate eps_N = exp(lnc - mu N / 2) on the loop side (y < y*) with N = 100
    prev = None; lnc = None
    for k in range(-30, -6):
        g = Ly.H(vv(ystar - mp.exp(mp.mpf(k)), 0), 100)[1]
        if prev is not None and (g > 0) != (prev > 0):
            lnc = (k - 0.5) + float(Ly.mu) * 50; break
        prev = g
    return Ly, ystar, lnc

def period_of(Ly, z, nmax):
    w = z; best = (None, mp.mpf(1))
    for k in range(1, nmax + 1):
        w = Ly.H(w, 2)
        d = abs(w[0] - z[0]) + abs(w[1] - z[1])
        if d < best[1]: best = (k, d)
        if d < mp.mpf('1e-18'): return k, float(d)
    return best[0], float(best[1])

def find(task):
    E, N, ystar_s, lnc = task
    t0 = time.time()
    Ly = Layer(E); ystar = mp.mpf(ystar_s); mu = float(Ly.mu)
    G = lambda le: Ly.H(vv(ystar - mp.exp(mp.mpf(le)), 0), N)[1]
    le0 = lnc - mu * N / 2
    a, b = le0 - 0.7, le0 + 0.7
    ga, gb = G(a), G(b); tries = 0
    while (ga > 0) == (gb > 0) and tries < 4:
        a -= 0.7; b += 0.7; ga, gb = G(a), G(b); tries += 1
    if (ga > 0) == (gb > 0):
        return dict(N=N, ok=False)
    while b - a > 2e-3:
        c = (a + b) / 2; gc = G(c)
        if (gc > 0) == (ga > 0): a, ga = c, gc
        else: b, gb = c, gc
    g = lambda e: Ly.H(vv(ystar - e, 0), N)[1]
    # secant with a tolerance relative to eps, then keep polishing while |g| still decreases
    e0, e1 = mp.exp(mp.mpf(a)), mp.exp(mp.mpf(b)); g0, g1 = g(e0), g(e1)
    best = (abs(g1), e1)
    for _ in range(40):
        if g1 == g0: break
        e2 = e1 - g1 * (e1 - e0) / (g1 - g0)
        e0, g0, e1 = e1, g1, e2
        g1 = g(e1)
        if abs(g1) < best[0]: best = (abs(g1), e1); stall = 0
        else:
            stall = stall + 1 if 'stall' in dir() else 1
            if stall >= 3: break
    eps = best[1]
    z = vv(ystar - eps, 0)
    _, A = Ly.H(z, 2 * N, True)
    tr = A[0, 0] + A[1, 1]; res = (2 - tr) / 4
    close = Ly.H(z, 2 * N)
    out = dict(N=N, ok=True, lneps=float(mp.log(eps)), residue=float(res), det=float(cross(*A.T)),
               closure=float(abs(close[0] - z[0]) + abs(close[1] - z[1])), y=mp.nstr(z[0], 34))
    for rot in (1, -1):
        Ly.P.mem.clear()
        zr = Ly.P(z, rot=rot)
        k, d = period_of(Ly, zr, N + 8)
        # which saddles does the rotated orbit visit?  (U, L are mirror images; M is the on-axis saddle)
        out[f'rot{rot:+d}'] = dict(period=k, closure=d, z=[mp.nstr(zr[0], 34), mp.nstr(zr[1], 34)])
    out['seconds'] = round(time.time() - t0, 1)
    return out

if __name__ == '__main__':
    E = sys.argv[1]; lo, hi, step = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]); outp = sys.argv[5]
    Ly, ystar, lnc = setup(E)
    print(f'E={E} y*={mp.nstr(ystar, 20)} mu={mp.nstr(Ly.mu, 10)} lnc={lnc:.2f}', flush=True)
    tasks = [(E, N, mp.nstr(ystar, 40), lnc) for N in range(lo, hi + 1, step)]
    with Pool(30) as pool:
        rows = pool.map(find, tasks, chunksize=1)
    json.dump(dict(E=E, ystar=mp.nstr(ystar, 40), mu=float(Ly.mu), lnc=lnc, rows=rows), open(outp, 'w'), indent=1)
    print('  N   ln(eps)   residue          closure   period after rotation (+120 / -120)   secs')
    for r in rows:
        if not r['ok']: print(f"{r['N']:4d}  no bracket"); continue
        print(f"{r['N']:4d} {r['lneps']:9.3f} {r['residue']:+.6e} {r['closure']:.1e}   {r['rot+1']['period']} ({r['rot+1']['closure']:.0e}) / {r['rot-1']['period']} ({r['rot-1']['closure']:.0e})   {r['seconds']}")
