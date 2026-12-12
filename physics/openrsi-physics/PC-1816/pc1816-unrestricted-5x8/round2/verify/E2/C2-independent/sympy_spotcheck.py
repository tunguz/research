#!/usr/bin/env python3
"""Third-arithmetic spot check (sympy exact algebraic numbers, w = -1/2 + sqrt(3) i/2)
of condition (c), -(H0 + sum H_w) positive definite, for 6 random pairs."""
import json, random, sympy as s
R = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results'
recs = []
for f in ['anystate_certs', 'anystate_certs5']:
    for l in open(R + '/' + f + '.jsonl'):
        if l.strip():
            r = json.loads(l)
            if r.get('all_pairs_certified'):
                recs.append(r)
rng = random.Random(5)
w = s.Rational(-1, 2) + s.sqrt(3) * s.I / 2
out = []
for r in rng.sample(recs, 6):
    p = rng.choice(r['pairs']); c = p['certificate']
    def M(Hs): return s.Matrix(3, 3, lambda i, j: s.Rational(Hs[i][j][0]) + s.Rational(Hs[i][j][1]) * w)
    S = M(c['H0'])
    for _, Hs in c['words']:
        S = S + M(Hs)
    N = (-S).applyfunc(s.expand)
    t = s.symbols('t')
    cp = s.Poly(s.expand((t * s.eye(3) - N).det()), t).all_coeffs()
    cp = [s.nsimplify(s.expand(x)) for x in cp]
    ok = all(s.im(x) == 0 for x in cp) and cp[1] < 0 and cp[2] > 0 and cp[3] < 0
    out.append({'idx': r['idx'], 'pair': p['pair'], 'pd': bool(ok), 'charpoly_float': [float(s.re(x)) for x in cp]})
json.dump(out, open('sympy_spotcheck.json', 'w'), indent=1)
print(json.dumps([(o['idx'], o['pd']) for o in out]))
