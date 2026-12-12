#!/usr/bin/env python3
"""Independent rebuild of the POVM-cone generators (own code, no evaluator
functions) for the 10 lowest-bound records and comparison with the track's
Cone(C).masks/lines/planes: every rank-one Bob element v that is blocked by a
word must be orthogonal to an Alice ray of it; eligible v are (a) common
perpendiculars of two non-parallel Alice rays, (b) generic vectors of a-perp.
For each generator we compute the set of words it blocks directly from the
definition (word w blocked by v iff some ray of w is orthogonal to v), and
check the two generator families coincide (as sets of (ray, word-set))."""
import itertools, json, os, sys
import numpy as np
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)
HERE = os.path.dirname(os.path.abspath(__file__))

def main():
    from common import alice_from, Config, PC, LS
    recs = sorted([json.loads(l) for l in open(os.path.join(SURV, 'results', 'e57_seven.jsonl'))], key=lambda r: r['lb'])[:10]
    out = []
    LS.init('e57')
    for r in recs:
        idx = r['idx']
        bases = [[np.array(LS.RAYS[i]) for i in LS.BASES[b]] for b in idx]
        rays = [v for B in bases for v in B]
        words = list(itertools.product(range(3), repeat=len(bases)))
        orth = lambda a, b: abs(np.vdot(a, b)) < 1e-9
        par = lambda a, b: abs(abs(np.vdot(a, b)) - 1) < 1e-9
        lines = []
        for a, b in itertools.combinations(rays, 2):
            if par(a, b):
                continue
            c = np.conj(np.cross(a, b)); c /= np.linalg.norm(c)
            if not any(par(c, d) for d in lines):
                lines.append(c)
        distinct = []
        for a in rays:
            if not any(par(a, d) for d in distinct):
                distinct.append(a)
        Wd = np.array(words)
        def blocked(pred):
            slots = [(x, o) for x in range(len(bases)) for o in range(3) if pred(bases[x][o])]
            hit = np.zeros(len(words), bool)
            for x, o in slots:
                hit |= (Wd[:, x] == o)
            return frozenset(np.nonzero(hit)[0].tolist())
        def blocked_by_line(v):
            return blocked(lambda a: orth(a, v))
        def blocked_by_plane(a0):
            return blocked(lambda a: par(a, a0))
        mineL = [(v, blocked_by_line(v)) for v in lines]
        mineP = [(a, blocked_by_plane(a)) for a in distinct]
        C = Config(alice_from('e57', idx))
        cone = PC.Cone(C, None)
        def toset(m):
            return frozenset(i for i in range(len(words)) if (m >> i) & 1)
        theirL = [(cone.lines[g], toset(cone.masks[g])) for g in range(cone.nl)]
        theirP = [(None, toset(cone.masks[cone.nl + p])) for p in range(len(cone.planes))]
        # match lines by ray
        okL = len(mineL) == len(theirL) and all(any(par(v, u) and s == t for u, t in theirL) for v, s in mineL)
        okP = len(mineP) == len(theirP) and sorted(map(sorted, [s for _, s in mineP])) == sorted(map(sorted, [s for _, s in theirP]))
        # word order check: track's word i must equal itertools.product order
        okW = list(C.words) == words
        res = {'idx': idx, 'n_lines_own': len(mineL), 'n_lines_track': len(theirL), 'lines_match': bool(okL),
               'n_planes_own': len(mineP), 'n_planes_track': len(theirP), 'planes_match': bool(okP), 'word_order_match': okW}
        out.append(res)
        print(res, flush=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'generator_check.json'), 'w'), indent=1)

if __name__ == '__main__':
    main()
