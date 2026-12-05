"""Do the certificate's 199- and 200-cycles coincide with rotated copies of the symmetric loop orbits?"""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
SEARCH = HERE.parent / 'hh30-search'
sys.path.insert(0, str(HERE)); sys.path.insert(0, str(SEARCH / 'search'))
import sys, json
from lib import *
cert = json.load(open(HERE.parent / 'submission' / 'certificate.json'))
boxes = [(h['name'], vv(*map(mp.mpf, h['center'])), vv(*map(mp.mpf, h['u'])), vv(*map(mp.mpf, h['s']))) for h in cert['hsets']]
C = np.array([fl(b[1]) for b in boxes])
data = json.load(open(HERE / 'results' / 'orbits_E0.0460527475.json'))
Ly = Layer(data['E'])
rows = {r['N']: r for r in data['rows'] if r['ok']}
for N in (199, 200, 201, 202):
    r = rows[N]
    for rot in ('rot+1', 'rot-1'):
        z = vv(*map(mp.mpf, r[rot]['z'])); per = r[rot]['period']
        inside = 0; names = []; worst = 0.
        w = z
        for k in range(per):
            i = int(np.argmin(((C - fl(w)) ** 2).sum(axis=1)))
            name, c, u, s = boxes[i]
            ab = fl(coordinates(w - c, u, s))
            if max(abs(ab)) <= 1: inside += 1; worst = max(worst, max(abs(ab)))
            names.append(name if max(abs(ab)) <= 1 else '-')
            w = Ly.H(w, 2)
        print(f'outer N={N} residue={r["residue"]:+.3f} {rot}: period {per}; points inside certificate boxes: {inside}/{per}; '
              f'max |a|,|b| among those inside = {worst:.3f}; first visited: {names[:6]}')
