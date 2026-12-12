import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'repro'))
if __name__ == '__main__':
    import exact_engine as E, gpoly as G
    st = json.load(open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/nonmax/results/cegar_P4B11_state.json'))
    edges = [tuple(map(tuple, e)) for e in st['cores'][16]]
    cert, cl = E.certify_combinatorial(4, edges, False)
    E.MODE[0] = 'A'; E.NO_SAME_SOURCE[0] = True
    expr, steps, res = E.reduce_with_reference(cl, 3, max_res_deg=60)
    A = E.alg()
    X2 = G.matmul(A.B, A.B)
    for r in E.dedupe_residuals(res):
        p = r['poly']
        print('deg', p.degree(), 'rel', r['a'], r['b'], 'm', r['m'], 'removed', r['removed'], 'nterms', len(p.t))
        if p.degree() == 2:
            print('   poly =', p)
            for (i, j) in ((0, 1), (0, 2), (1, 2)):
                q = X2[i][j]
                for c in (q, q.conj()):
                    m0 = next(iter(c.t)); a, b = c.t[m0]
                    if m0 in p.t:
                        from fractions import Fraction
                        cc, dd = p.t[m0]; den = Fraction(a*a+b*b)
                        cr, ci = (cc*a+dd*b)/den, (dd*a-cc*b)/den
                        if (p - c * G.Poly.const(cr, ci)).is_zero():
                            print('   equals', (cr, ci), 'x', '(X^2)_%d%d' % (i, j) if c is q else 'conj((X^2)_%d%d)' % (i, j))
