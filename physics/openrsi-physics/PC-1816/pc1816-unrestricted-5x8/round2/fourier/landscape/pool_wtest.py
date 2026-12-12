#!/usr/bin/env python3
"""For each closed-set orbit representative T (from closed_bfs), test whether its
feasibility region R(T) = {G : Tr G = 1, G in cone(elig T)} meets W_A (the
relaxation of W by the active word cones found in w_map; W is contained in W_A,
so 'no' is a valid exclusion).  Also records min/max of G33 over R(T) cap W_A.
Usage: pool_wtest.py closed.npz out.jsonl [part nparts]"""
import json, sys, os, time
import numpy as np
from fl_common import *

def main():
    inp, out = sys.argv[1], sys.argv[2]
    part = int(sys.argv[3]) if len(sys.argv) > 3 else 0
    nparts = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    S = Setup()
    A = json.load(open('w_map.jsonl.active.json'))
    d = np.load(inp)
    packed, sizes = d['packed'], d['sizes']
    order = np.argsort(-sizes)
    done = set()
    if os.path.exists(out):
        for l in open(out):
            done.add(json.loads(l)['i'])
    f = open(out, 'a')
    t0 = time.time()
    D33 = np.zeros((3, 3)); D33[2, 2] = 1.0
    for c, i in enumerate(order):
        if c % nparts != part or int(i) in done:
            continue
        T = bool_to_bits(np.unpackbits(packed[i])[:NW].astype(bool))
        E = S.elig(T)
        gl = S.gen_list(E)
        rec = {'i': int(i), 'size': int(sizes[i]), 'nlines': sum(1 for g in gl if g < S.nl), 'nplanes': sum(1 for g in gl if g >= S.nl)}
        span = [S.lines[g] for g in gl if g < S.nl] + [v for g in gl if g >= S.nl for v in S.planes[g - S.nl].T]
        if not span or np.linalg.matrix_rank(np.array(span), tol=1e-8) < 3:
            rec['meetsW'] = False; rec['why'] = 'rank<3'
        else:
            P = GProblem(S)
            P.add_cone(E)
            for w in A: P.add_word(w)
            st, G, obj, sol = P.solve(D=D33)
            if 'Solved' in st and 'Almost' not in st:
                rec['meetsW'] = True
                rec['G33min'] = float(obj)
                rec['Gmin'] = [[[float(z.real), float(z.imag)] for z in row] for row in G]
                st2, G2, obj2, _ = P.solve(D=-D33)
                rec['G33max'] = float(-obj2) if 'Solved' in st2 else None
            else:
                rec['meetsW'] = False if 'Infeasible' in st else None
                rec['status'] = st
        f.write(json.dumps(rec) + '\n'); f.flush()
        if c % 200 == 0:
            print(c, rec['size'], rec.get('meetsW'), '%.0fs' % (time.time() - t0), flush=True)

if __name__ == '__main__':
    main()
