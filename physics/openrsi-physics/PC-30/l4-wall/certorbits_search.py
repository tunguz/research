"""Robust search for the periodic orbit inside one cycle of a certificate (many starting boxes and offsets).

Usage: certorbits_search.py CERTIFICATE.json CYCLE_LENGTH
"""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
SEARCH = HERE.parent / 'hh30-search'
sys.path.insert(0, str(HERE)); sys.path.insert(0, str(SEARCH / 'search'))
import json
from multiprocessing import Pool
from lib import *

def load(path):
    cert = json.load(open(path))
    box = {h['name']: (vv(*map(mp.mpf, h['center'])), vv(*map(mp.mpf, h['u'])), vv(*map(mp.mpf, h['s']))) for h in cert['hsets']}
    out = {}
    for a, b in cert['coverings']: out.setdefault(a, []).append(b)
    branch = [n for n, v in out.items() if len(v) > 1][0]
    cycles = {}
    for first in out[branch]:
        cyc = [branch, first]
        while cyc[-1] != branch: cyc.append(out[cyc[-1]][0])
        cycles[len(cyc) - 1] = cyc[:-1]
    return cert, box, cycles

def attempt(task):
    path, L, start, a0, b0 = task
    cert, box, cycles = load(path); cyc = cycles[L]
    Ly = Layer(cert['E'])
    c, u, s = box[cyc[start]]
    z = c + mp.mpf(a0) * u + mp.mpf(b0) * s
    for it in range(30):
        w, A = Ly.H(z, 2 * L, True)
        e = w - z
        if max(abs(e[0]), abs(e[1])) < mp.mpf('1e-27'): break
        step = coordinates(e, *(A - np.eye(2)).T)
        ab = coordinates(step, u, s); m = max(abs(ab[0]), abs(ab[1]))
        if m > mp.mpf('0.4'): step = step * (mp.mpf('0.4') / m)
        z = z - step
        if max(abs(fl(coordinates(z - c, u, s)))) > 3: return None
    else:
        return None
    inside = 0; w = z
    for k in range(L):
        cc, uu, ss = box[cyc[(start + k) % L]]
        if max(abs(fl(coordinates(w - cc, uu, ss)))) <= 1: inside += 1
        w = Ly.H(w, 2)
    tr = A[0, 0] + A[1, 1]
    return dict(box=cyc[start], ab=[float(x) for x in fl(coordinates(z - c, u, s))], inside=inside, L=L,
                residue=float((2 - tr) / 4), trace=float(tr))

if __name__ == '__main__':
    path, L = sys.argv[1], int(sys.argv[2])
    tasks = [(path, L, st, a0, b0) for st in range(0, L, 9) for a0 in ('-0.5', '0', '0.5') for b0 in ('-0.5', '0', '0.5')]
    found = {}
    with Pool(30) as pool:
        for r in pool.imap_unordered(attempt, tasks, chunksize=1):
            if r and r['inside'] == L:
                key = round(r['residue'], 4)
                if key not in found:
                    found[key] = r
                    tr = r['trace']; lam = (abs(tr) + (tr * tr - 4) ** 0.5) / 2 if abs(tr) > 2 else None
                    print(f"cycle {L}: orbit through {r['box']} at (a,b)=({r['ab'][0]:+.3f},{r['ab'][1]:+.3f}); "
                          f"{r['inside']}/{L} points inside their boxes; residue {r['residue']:.6f}; multiplier {lam:.4f}", flush=True)
                    pool.terminate(); break
    if not found: print(f'cycle {L}: no orbit found that stays inside all boxes')
