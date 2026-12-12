"""L6 side check (exact integer arithmetic + SAT).

Pavicic (arXiv:2512.10483v1, 'Complete bases vs. KS', Fig. 3(a)) calls the Yu-Oh set
with all but three multiplicity-1 vertices added 'a KS set (in Cabello's notation,
non-KS in our) with 13 complete bases'.  That set is a subset of the full
extension of the Yu-Oh 13-ray set (every orthogonal pair completed to a basis by the
cross product; 25 rays).  If the full 25-ray extension admits a standard KS coloring
(every complete basis = orthogonal triple contains exactly one 1, no orthogonal pair has
two 1s), then every subset does as well, so Pavicic's 13-complete-basis set is not
KS-uncolorable in the sense used by Trandafir-Cabello Def. 1/3 (the notion relevant to
bipartite perfect strategies).  Pavicic's own coloring rule (paper's conditions (i),(ii))
also requires a 1 in every incomplete hyperedge; we evaluate that rule as well.
"""
import itertools
import json
import sys
from pysat.solvers import Solver


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def canon(v):
    # canonical representative of a real ray with integer coordinates
    from math import gcd
    g = 0
    for x in v:
        g = gcd(g, abs(x))
    v = tuple(x // g for x in v)
    for x in v:
        if x != 0:
            if x < 0:
                v = tuple(-y for y in v)
            break
    return v


yu_oh = [(1, 0, 0), (0, 1, 0), (0, 0, 1),
         (0, 1, 1), (0, 1, -1), (1, 0, 1), (1, 0, -1), (1, 1, 0), (1, -1, 0),
         (1, 1, 1), (-1, 1, 1), (1, -1, 1), (1, 1, -1)]
yu_oh = [canon(v) for v in yu_oh]
assert len(set(yu_oh)) == 13

# Yu-Oh hypergraph (13-16): its orthogonal pairs and triples
def ortho_structure(rays):
    pairs = [(i, j) for i, j in itertools.combinations(range(len(rays)), 2) if dot(rays[i], rays[j]) == 0]
    triples = [t for t in itertools.combinations(range(len(rays)), 3)
               if all(dot(rays[a], rays[b]) == 0 for a, b in itertools.combinations(t, 2))]
    return pairs, triples

p13, t13 = ortho_structure(yu_oh)
# hyperedges of the Yu-Oh MMPH: complete triples plus orthogonal pairs not inside a triple
in_triple = set()
for t in t13:
    for a, b in itertools.combinations(t, 2):
        in_triple.add((a, b))
incomplete13 = [p for p in p13 if p not in in_triple]

# full extension: complete every orthogonal pair to a basis
ext = list(yu_oh)
for i, j in p13:
    c = canon(cross(yu_oh[i], yu_oh[j]))
    if c not in ext:
        ext.append(c)
p25, t25 = ortho_structure(ext)


def ks_colorable(rays, pairs, triples, extra_atleast_one=()):
    n = len(rays)
    s = Solver(name='cadical195')
    for i, j in pairs:
        s.add_clause([-(i + 1), -(j + 1)])
    for t in triples:
        s.add_clause([k + 1 for k in t])
    for e in extra_atleast_one:
        s.add_clause([k + 1 for k in e])
    ok = s.solve()
    model = s.get_model() if ok else None
    s.delete()
    if ok:
        col = [1 if model[k] > 0 else 0 for k in range(n)]
        # independent re-check of the coloring
        assert all(col[i] + col[j] <= 1 for i, j in pairs)
        assert all(sum(col[k] for k in t) == 1 for t in triples)
        assert all(sum(col[k] for k in e) >= 1 for e in extra_atleast_one)
        return True, col
    return False, None


res = {}
res['yu_oh_rays'] = len(yu_oh)
res['yu_oh_complete_bases'] = len(t13)
res['yu_oh_incomplete_pairs'] = len(incomplete13)
res['yu_oh_hyperedges_total'] = len(t13) + len(incomplete13)
c13, col13 = ks_colorable(yu_oh, p13, t13)
res['yu_oh_standard_KS_colorable'] = c13
c13p, _ = ks_colorable(yu_oh, p13, t13, extra_atleast_one=incomplete13)
res['yu_oh_pavicic_rule_colorable'] = c13p
res['extension_rays'] = len(ext)
res['extension_complete_bases'] = len(t25)
res['extension_orthogonal_pairs'] = len(p25)
c25, col25 = ks_colorable(ext, p25, t25)
res['extension_standard_KS_colorable'] = c25
res['extension_coloring'] = {str(ext[k]): col25[k] for k in range(len(ext))} if c25 else None

# Partial extensions: drop 3 of the 12 added rays (all 220 choices); count complete bases,
# and test (a) the standard KS rule and (b) Pavicic's rule (a 1 in each incomplete hyperedge,
# the incomplete hyperedges being the original Yu-Oh pairs whose completion was dropped).
added = list(range(13, len(ext)))
partial = []
for drop in itertools.combinations(added, 3):
    keep = [k for k in range(len(ext)) if k not in drop]
    rays = [ext[k] for k in keep]
    pp, tt = ortho_structure(rays)
    # incomplete hyperedges: original Yu-Oh orthogonal pairs (from the 13-16 MMPH) whose
    # completing vector was dropped
    idx = {ext[k]: n for n, k in enumerate(keep)}
    inc = []
    for i, j in incomplete13:
        c = canon(cross(yu_oh[i], yu_oh[j]))
        if c not in idx:
            inc.append((idx[yu_oh[i]], idx[yu_oh[j]]))
    std, _ = ks_colorable(rays, pp, tt)
    pav, _ = ks_colorable(rays, pp, tt, extra_atleast_one=inc)
    partial.append({'dropped': [ext[k] for k in drop], 'rays': len(rays), 'complete_bases': len(tt),
                    'incomplete_hyperedges': len(inc), 'standard_KS_colorable': std,
                    'pavicic_rule_colorable': pav})
res['partial_extensions_checked'] = len(partial)
res['partial_complete_basis_counts'] = sorted(set(p['complete_bases'] for p in partial))
res['partial_all_standard_KS_colorable'] = all(p['standard_KS_colorable'] for p in partial)
res['partial_13_bases_pavicic_contextual_count'] = sum(1 for p in partial if p['complete_bases'] == 13 and not p['pavicic_rule_colorable'])
res['partial_13_bases_count'] = sum(1 for p in partial if p['complete_bases'] == 13)

print(json.dumps({k: v for k, v in res.items() if k != 'extension_coloring'}, indent=1))
with open(sys.argv[1] if len(sys.argv) > 1 else 'yuoh_extension_check.json', 'w') as f:
    json.dump(res, f, indent=1)
