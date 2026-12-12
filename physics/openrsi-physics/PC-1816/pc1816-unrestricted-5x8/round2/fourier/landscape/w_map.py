#!/usr/bin/env python3
"""Map W (admissible marginals: every word excludable) by support functions.
Active-set SDP: reduced word set A (closed under the symmetry group), solve
max <D,G> over W_A (a relaxation, so the value is an upper bound on h_W(D));
verify the maximiser against all 2187 word cones; add violated words; repeat.
Output: JSON lines with direction, support (upper bound), maximiser, verified flag."""
import json, sys, time, os
import numpy as np
os.environ.setdefault('OMP_NUM_THREADS', '1')
from fl_common import *

def word_in_cone(S, w, G, tol=1e-7):
    ok, d = cone_feasible(S, S.elig_word[w] & (((1 << (S.ng - S.nl)) - 1) << S.nl), G, tol)
    return ok, d

def main():
    out = sys.argv[1]; ndir = int(sys.argv[2]); seed = int(sys.argv[3])
    S = Setup(); sym = S.symmetries()
    L = gellmann()
    rng = np.random.default_rng(seed)
    dirs = []
    for k in range(8):
        for sg in (1, -1):
            dirs.append(('gm%d%s' % (k, '+' if sg > 0 else '-'), sg * L[k]))
    us = [np.eye(3)[i] for i in range(3)]
    w3 = np.exp(2j * np.pi / 3); z6 = np.exp(1j * np.pi / 3)
    for a in range(6):
        us.append(np.array([1, z6 ** a, 0]) / np.sqrt(2)); us.append(np.array([1, 0, z6 ** a]) / np.sqrt(2)); us.append(np.array([0, 1, z6 ** a]) / np.sqrt(2))
        for b in range(6):
            us.append(np.array([1, z6 ** a, z6 ** b]) / np.sqrt(3))
    for u in us:
        P_ = np.outer(u, u.conj()) - np.eye(3) / 3
        dirs.append(('u+', P_)); dirs.append(('u-', -P_))
    for i in range(ndir):
        x = rng.normal(size=8); x /= np.linalg.norm(x)
        D = sum(x[k] * L[k] for k in range(8))
        dirs.append(('rnd', D))
    # active words: start from a full solve in direction gm7-
    done = set()
    if os.path.exists(out):
        for line in open(out):
            done.add(json.loads(line)['idx'])
    A = set()
    act_file = out + '.active.json'
    if os.path.exists(act_file):
        A = set(json.load(open(act_file)))
    def close_under_group(ws):
        res = set()
        for w in ws:
            for s in sym:
                res.add(int(s['word_perm'][w]))
        return res
    if not A:
        P = GProblem(S)
        for w in range(NW): P.add_word(w)
        st, G, obj, sol = P.solve(D=L[7])
        z = np.array(sol.z)
        # zero-cone rows: 1 (trace) + 9 per word
        act = []
        for w in range(NW):
            n = np.linalg.norm(z[1 + 9 * w: 1 + 9 * w + 9])
            if n > 1e-6: act.append(w)
        A = close_under_group(act)
        print('initial active', len(act), 'closed', len(A), flush=True)
    f = open(out, 'a')
    t0 = time.time()
    for idx, (kind, D) in enumerate(dirs):
        if idx in done: continue
        D = (D + D.conj().T) / 2
        D = D - np.trace(D) / 3 * np.eye(3)
        nD = np.linalg.norm(D)
        D = D / nD
        for rnd in range(20):
            P = GProblem(S)
            Al = sorted(A)
            for w in Al: P.add_word(w)
            st, G, obj, sol = P.solve(D=-D)
            val = -obj
            # verify all words
            bad = []
            for w in range(NW):
                ok, d = word_in_cone(S, w, G, tol=1e-6)
                if not ok: bad.append((d, w))
            if not bad: break
            bad.sort(reverse=True)
            A |= close_under_group([w for _, w in bad[:20]])
            json.dump(sorted(A), open(act_file, 'w'))
        ev = np.linalg.eigvalsh(G)
        stab = len(S.stabilizer(G, tol=1e-6))
        rec = {'idx': idx, 'kind': kind, 'D_coords': coords_from_G(D).tolist(), 'support_upper': float(val) - float(np.trace(D @ np.eye(3) / 3).real),
               'h_raw': float(val), 'status': st, 'verified': not bad, 'nbad': len(bad), 'rounds': rnd + 1, 'nactive': len(A),
               'G': [[[float(z.real), float(z.imag)] for z in row] for row in G], 'eig': ev.tolist(), 'stab': stab,
               'dist_I3': float(np.linalg.norm(G - np.eye(3) / 3)), 'time': round(time.time() - t0, 1)}
        f.write(json.dumps(rec) + '\n'); f.flush()
        print(idx, kind, 'h=%.6f' % val, 'ver', not bad, 'eig', np.round(ev, 4), 'stab', stab, 'nA', len(A), '%.0fs' % (time.time() - t0), flush=True)

if __name__ == '__main__':
    main()
