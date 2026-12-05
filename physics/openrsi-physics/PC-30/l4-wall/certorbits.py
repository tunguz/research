"""Find the actual periodic orbits inside the certificate's 199- and 200-cycles and compute their residues."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
SEARCH = HERE.parent / 'hh30-search'
sys.path.insert(0, str(HERE)); sys.path.insert(0, str(SEARCH / 'search'))
import sys, json
from lib import *
cert = json.load(open(sys.argv[1] if len(sys.argv) > 1 else HERE.parent / 'submission' / 'certificate.json'))
box = {h['name']: (vv(*map(mp.mpf, h['center'])), vv(*map(mp.mpf, h['u'])), vv(*map(mp.mpf, h['s']))) for h in cert['hsets']}
out = {}
for a, b in cert['coverings']: out.setdefault(a, []).append(b)
branch = [n for n, v in out.items() if len(v) > 1][0]
cycles = []
for first in out[branch]:
    cyc = [branch, first]
    while cyc[-1] != branch: cyc.append(out[cyc[-1]][0])
    cycles.append(cyc[:-1])
Ly = Layer(cert['E'])
for cyc in cycles:
    L = len(cyc)
    best = None
    for start in (L // 4, L // 2, 3 * L // 4, 0):
        name = cyc[start]; c, u, s = box[name]
        z = c.copy(); ok = False
        for it in range(40):
            w, A = Ly.H(z, 2 * L, True)
            e = w - z
            err = max(abs(e[0]), abs(e[1]))
            if err < mp.mpf('1e-27'): ok = True; break
            B = A - np.eye(2)
            step = coordinates(e, *B.T)
            ab = coordinates(step, u, s)                 # step in box units
            m = max(abs(ab[0]), abs(ab[1]))
            if m > mp.mpf('0.5'): step = step * (mp.mpf('0.5') / m)   # stay within the box scale
            z = z - step
        ab0 = fl(coordinates(z - c, u, s))
        if ok and max(abs(ab0)) <= 1:
            # verify the orbit stays inside the boxes of the cycle all the way round
            inside = 0; w = z
            for k in range(L):
                cc, uu, ss = box[cyc[(start + k) % L]]
                if max(abs(fl(coordinates(w - cc, uu, ss)))) <= 1: inside += 1
                w = Ly.H(w, 2)
            tr = A[0, 0] + A[1, 1]
            best = (name, it, ab0, inside, (2 - tr) / 4, tr)
            break
    if best is None:
        print(f'cycle of length {L}: Newton did not converge inside a box'); continue
    name, it, ab0, inside, res, tr = best
    lamb = (abs(tr) + mp.sqrt(tr * tr - 4)) / 2 if abs(tr) > 2 else None
    print(f'cycle of length {L}: periodic orbit found in {name} at (a,b)=({ab0[0]:+.3f},{ab0[1]:+.3f}) after {it} Newton steps; '
          f'{inside}/{L} points inside their boxes; residue = {mp.nstr(res, 8)}, trace = {mp.nstr(tr, 8)}, '
          f'multiplier = {mp.nstr(lamb, 6) if lamb else "elliptic"}')
