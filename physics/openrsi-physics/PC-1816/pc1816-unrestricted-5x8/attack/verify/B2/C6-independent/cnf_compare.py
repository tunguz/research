#!/usr/bin/env python3
"""C6 independent check: is B1's archived CNF (certify/sat_proof/P4B11_exact.cnf.gz) the SAME model as
B2's (cegar4x11/proof/P4B11_B2.cnf.gz), and is every clause of B1's CNF either a base-model clause or a
relabelling image of one of the sets B1 says it blocked (25 archived cores + 2 new sets)?

Independent of the tracks' scripts: the relabelling orbits are generated here from scratch (settings
permuted by S_4, outcomes permuted by S_3 inside each setting), and the edge-variable numbering is derived
from graph_sat.build's code (the first 54 IDPool ids are the cross edges in itertools.combinations order);
the derivation is double-checked against the archived graph_sat.build itself (read-only import).

usage: cnf_compare.py OUT_JSON
"""
import gzip
import itertools
import json
import os
import sys

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
B1_CNF = ROOT + '/attack/exact/certify/sat_proof/P4B11_exact.cnf.gz'
B1_JSON = ROOT + '/attack/exact/certify/sat_proof/P4B11_exact.json'
B1_EXTRA = ROOT + '/attack/exact/certify/exact_cegar_X4_state.json'
B1_CERTS = ROOT + '/attack/exact/certify/certificates'
ARCH = ROOT + '/nonmax/results/cegar_P4B11_state.json'
B2_CNF = ROOT + '/attack/exact/cegar4x11/proof/P4B11_B2.cnf.gz'
B2_STATE = ROOT + '/attack/exact/cegar4x11/state_fresh.json'


def read_cnf(fn):
    hdr = None
    cls = []
    cur = []
    with gzip.open(fn, 'rt') as f:
        for line in f:
            if line.startswith('c'):
                continue
            if line.startswith('p'):
                hdr = tuple(int(x) for x in line.split()[2:4])
                continue
            for tok in line.split():
                v = int(tok)
                if v == 0:
                    cls.append(tuple(sorted(set(cur))))
                    cur = []
                else:
                    cur.append(v)
    assert not cur
    return hdr, cls


def main():
    out = {}
    P = 4
    V = [(x, i) for x in range(P) for i in range(3)]
    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    NE = len(cross)
    evar = {e: k + 1 for k, e in enumerate(cross)}  # derived from graph_sat.build code
    out['n_edge_vars'] = NE

    # double-check numbering against the archived model code (read-only import)
    sys.path.insert(0, ROOT + '/nonmax')
    import graph_sat as GS
    cnf, pool, V2, cross2 = GS.build(P, 11, None, True, False)
    ok_num = all(pool.id(('e', u, v)) == evar[(u, v)] for (u, v) in cross)
    out['edge_numbering_matches_graph_sat'] = ok_num
    assert ok_num

    # orbits under S_4 (settings) x S_3^4 (outcomes per setting)
    perms3 = list(itertools.permutations(range(3)))
    group = []
    for f in itertools.permutations(range(P)):
        for pr in itertools.product(perms3, repeat=P):
            group.append((f, pr))
    out['group_order'] = len(group)

    def img_clause(core, g):
        f, pr = g
        s = set()
        for (a, b) in core:
            u = (f[a[0]], pr[a[0]][a[1]])
            v = (f[b[0]], pr[b[0]][b[1]])
            if u > v:
                u, v = v, u
            s.add(-evar[(u, v)])
        return tuple(sorted(s))

    def orbit(core):
        return {img_clause(core, g) for g in group}

    b1info = json.load(open(B1_JSON))
    arch = json.load(open(ARCH))['cores']
    sel = b1info['blocked_saved_cores']
    extra = json.load(open(B1_EXTRA))['cores']
    # which archived cores have B1 certificate files
    cert_files = sorted(fn for fn in os.listdir(B1_CERTS) if fn.startswith('P4_core'))
    cert_idx = [int(fn[7:10]) for fn in cert_files]
    out['b1_blocked_indices'] = sel
    out['b1_cert_file_indices'] = cert_idx
    out['b1_blocked_equals_cert_files'] = (sorted(sel) == cert_idx)
    xfiles = sorted(fn for fn in os.listdir(B1_CERTS) if fn.startswith('X4_core'))
    out['b1_extra_cert_files'] = xfiles
    methods = {}
    for fn in cert_files + xfiles:
        d = json.load(open(os.path.join(B1_CERTS, fn)))
        m = d.get('method') or d.get('type') or d.get('kind') or '?'
        methods[fn] = m
    out['b1_cert_methods'] = methods
    # do the X4 certificate files certify exactly the extra sets?
    xmatch = []
    for k, fn in enumerate(xfiles):
        d = json.load(open(os.path.join(B1_CERTS, fn)))
        ce = d.get('core') or d.get('edges') or d.get('set')
        if ce is not None and k < len(extra):
            A = {tuple(sorted((tuple(a), tuple(b)))) for a, b in ce}
            Bset = {tuple(sorted((tuple(a), tuple(b)))) for a, b in extra[k]}
            xmatch.append(A == Bset)
        else:
            xmatch.append(None)
    out['b1_extra_cert_core_matches'] = xmatch
    # do the P4 certificate files certify exactly the archived cores that are blocked?
    pmatch = {}
    for k in sel:
        d = json.load(open(os.path.join(B1_CERTS, f'P4_core{k:03d}.json')))
        A = {tuple(sorted((tuple(a), tuple(b)))) for a, b in d['edges']}
        Bset = {tuple(sorted((tuple(a), tuple(b)))) for a, b in arch[k]}
        pmatch[k] = (A == Bset, d.get('assumptions'))
    out['b1_p4_cert_core_matches_all'] = all(v[0] for v in pmatch.values())
    out['b1_cert_assumptions'] = sorted({json.dumps(v[1], sort_keys=True) for v in pmatch.values()} |
        {json.dumps(json.load(open(os.path.join(B1_CERTS, fn))).get('assumptions'), sort_keys=True) for fn in xfiles})

    b1_sets = [arch[k] for k in sel] + extra
    orb1 = set()
    per = []
    for C in b1_sets:
        o = orbit(C)
        per.append(len(o))
        orb1 |= o
    out['b1_orbit_sizes'] = per
    out['b1_orbit_union'] = len(orb1)

    h1, c1 = read_cnf(B1_CNF)
    h2, c2 = read_cnf(B2_CNF)
    out['b1_header'] = h1
    out['b2_header'] = h2
    out['b1_clauses'] = len(c1)
    out['b2_clauses'] = len(c2)
    base = [tuple(sorted(set(c))) for c in cnf.clauses]
    import symbreak
    from cegar import canon

    def ev(u, v):
        u, v = canon((u, v))
        return pool.id(('e', u, v))
    sb = [tuple(sorted(set(c))) for c in symbreak.clauses(P, ev, pool)]
    out['graph_sat_clauses'] = len(base)
    out['symbreak_clauses'] = len(sb)
    baseset = set(base) | set(sb)
    S1 = set(c1)
    S2 = set(c2)
    out['b1_distinct_clauses'] = len(S1)
    out['b2_distinct_clauses'] = len(S2)
    out['base_subset_of_b1'] = baseset <= S1
    out['base_subset_of_b2'] = baseset <= S2
    r1 = S1 - baseset
    r2 = S2 - baseset
    out['b1_nonbase'] = len(r1)
    out['b2_nonbase'] = len(r2)
    allneg_edge = lambda c: all(l < 0 and -l <= NE for l in c)
    out['b1_nonbase_all_negative_edge'] = all(allneg_edge(c) for c in r1)
    out['b2_nonbase_all_negative_edge'] = all(allneg_edge(c) for c in r2)
    out['b1_nonbase_subset_of_claimed_orbits'] = r1 <= orb1
    out['b1_nonbase_minus_orbits'] = len(r1 - orb1)
    out['b1_claimed_orbits_minus_cnf'] = len(orb1 - S1)
    # B2 side (for the 'same model' comparison)
    st2 = json.load(open(B2_STATE))
    cores2 = st2.get('cores') or st2.get('exact_cores') or []
    orb2 = set()
    for C in cores2:
        orb2 |= orbit(C)
    out['b2_state_cores'] = len(cores2)
    out['b2_orbit_union'] = len(orb2)
    out['b2_nonbase_subset_of_orbits'] = r2 <= orb2
    out['b2_orbits_minus_cnf'] = len(orb2 - S2)
    # same-model check: identical base parts; and base vars cover all vars
    out['b1_max_var'] = max(abs(l) for c in c1 for l in c)
    out['b2_max_var'] = max(abs(l) for c in c2 for l in c)
    out['b1_multiset_equals_set'] = (len(c1) == len(S1))
    json.dump(out, open(sys.argv[1], 'w'), indent=1)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
