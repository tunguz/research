"""Second exact check (sympy, omega = (-1 + sqrt(3) i)/2, projector method)
of every non-membership separator in sepcert_results.json and
sepcert_boundary_results.json: H Hermitian, M = Q H Q (Q = (a^dag a) I - a a^dag)
has char-poly coefficients e1, e2 >= 0 and det = 0 (PSD on a^perp), tr(HG) < 0."""
import json, os, sys
import sympy as sy
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import zcheck as Z
CERTS = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/phasecopy/certs'
w = (-1 + sy.sqrt(3) * sy.I) / 2
def el(p, q): return sy.Rational(p) + sy.Rational(q) * w
def M(Mpq): return sy.Matrix(3, 3, lambda i, j: el(*Mpq[i][j]))
allres = []
for fn in (sys.argv[2:] or ('sepcert_results.json', 'sepcert_boundary_results.json')):
    for s in json.load(open(fn)):
        if not s['exact_outside_W']:
            continue
        cert = json.load(open(os.path.join(CERTS, s['file'])))
        cols, bases = Z.build_config(cert)
        P = [q for q in cert['points'] if q['label'] == s['label']][0]
        G = M(P['G']); H = M(s['H_exact_pq'])
        herm = sy.simplify(sy.expand(H - H.H)) == sy.zeros(3, 3)
        ok = herm
        for x, o in enumerate(s['word']):
            a = sy.Matrix([el(*t) for t in bases[x][o]])
            Q = sy.expand((a.H * a)[0, 0]) * sy.eye(3) - a * a.H
            Mm = (Q * H * Q).applyfunc(sy.expand)
            e1 = sy.nsimplify(sy.expand(Mm.trace()))
            e2 = sy.expand(sum(Mm[i, i] * Mm[j, j] - Mm[i, j] * Mm[j, i] for i in range(3) for j in range(i + 1, 3)))
            e3 = sy.expand(Mm.det())
            e1, e2, e3 = [sy.simplify(e) for e in (e1, e2, e3)]
            if not (sy.im(e1) == 0 and sy.im(e2) == 0 and e1 >= 0 and e2 >= 0 and e3 == 0):
                ok = False
        t = sy.simplify(sy.expand((H * G).trace()))
        ok = ok and sy.im(t) == 0 and t < 0
        allres.append({'file': s['file'], 'label': s['label'], 'sympy_ok': bool(ok), 'trHG': str(sy.N(t, 6))})
        print(s['file'], s['label'], 'sympy_ok=%s' % bool(ok), 'tr(HG)=%s' % sy.N(t, 6), flush=True)
json.dump(allres, open(sys.argv[1] if len(sys.argv) > 1 else 'sympy_sepcheck.json', 'w'), indent=1)
print('sympy-confirmed', sum(1 for r in allres if r['sympy_ok']), 'of', len(allres))
