import json, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import exact_engine as E, gpoly as G
ST = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/nonmax/results/cegar_P4B11_state.json'
core = json.load(open(ST))['cores'][16]
edges = [tuple(map(tuple, e)) for e in core]
cl = E.Closure(4, edges, False, E.POWER_LIMIT); cl.saturate()
for nss, mode, ref in ((True, 'B', 1), (True, 'A', 3)):
    E.NO_SAME_SOURCE[0] = nss; E.MODE[0] = mode
    expr, steps, res = E.reduce_with_reference(cl, ref, max_res_deg=40)
    for r in E.dedupe_residuals(res):
        a, b, m = tuple(r['a']), tuple(r['b']), r['m']
        pre = E.vec_degree(expr[a]) + E.vec_degree(expr[b]) + E.mdeg(m - 1)
        print(mode, ref, 'rel', a, b, 'm', m, 'pre-strip', pre, 'removed', r['removed'], 'stripped deg', r['poly'].degree(), 'nterms', len(r['poly'].t))
        if r['poly'].degree() == 2:
            print('   poly:', {tuple(G.NAMES[i] + ('^%d' % e if e > 1 else '') for i, e in enumerate(mm) if e): c for mm, c in r['poly'].t.items()})
