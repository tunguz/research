#!/usr/bin/env python3
"""C6-logic audit (adversarial verification of track B2 claim C6).

Checks what B1's archived CNF (attack/exact/certify/sat_proof/P4B11_exact.cnf.gz) actually contains:
  (1) its first clauses are exactly graph_sat.build(4, 11, None, True, False) and then
      symbreak.clauses (the same base + lex prefix that B2's CNF uses; compared clause by clause
      with B2's CNF as well);
  (2) every remaining clause is a negative clause over edge variables, and the set of these edge
      sets equals the union of the full relabelling orbits of B1's 27 blocked sets
      (25 archived cores selected by certificate-file existence + 2 extra sets of
      exact_cegar_X4_state.json), with orbits recomputed here independently
      (all 4! setting permutations x 6^4 outcome permutations);
  (3) writes a negative-control CNF = B1's CNF minus every clause that is an image ONLY of the two
      extra (X4) sets.  B1's own log (logs/sat_P4B11_certified.json) says the 25-core formula is SAT,
      so a sound checker must reject B1's proof against this CNF.
Also reports overlap between B1's and B2's blocked orbits.

usage: audit_B1_cnf.py OUT_JSON NEG_CNF_GZ
"""
import gzip
import itertools
import json
import os
import sys

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
NONMAX = os.path.join(ROOT, 'nonmax')
sys.path.insert(0, NONMAX)
B1CNF = os.path.join(ROOT, 'attack/exact/certify/sat_proof/P4B11_exact.cnf.gz')
B2CNF = os.path.join(ROOT, 'attack/exact/cegar4x11/proof/P4B11_B2.cnf.gz')
STATE = os.path.join(ROOT, 'nonmax/results/cegar_P4B11_state.json')
X4 = os.path.join(ROOT, 'attack/exact/certify/exact_cegar_X4_state.json')
B2STATE = os.path.join(ROOT, 'attack/exact/cegar4x11/state_fresh.json')
CERTDIR = os.path.join(ROOT, 'attack/exact/certify/certificates')


def read_cnf(path):
    hdr = None
    cls = []
    cur = []
    with gzip.open(path, 'rt') as f:
        for line in f:
            if line.startswith('c'):
                continue
            if line.startswith('p'):
                hdr = line.split()
                continue
            for tok in line.split():
                x = int(tok)
                if x == 0:
                    cls.append(tuple(cur))
                    cur = []
                else:
                    cur.append(x)
    assert not cur
    return hdr, cls


def orbit(C, P):
    out = set()
    C = [(tuple(u), tuple(v)) for u, v in C]
    for sig in itertools.permutations(range(P)):
        for pis in itertools.product(itertools.permutations(range(3)), repeat=P):
            out.add(frozenset(frozenset(((sig[u[0]], pis[u[0]][u[1]]), (sig[v[0]], pis[v[0]][v[1]])))
                              for u, v in C))
    return out


def main():
    out_json, neg_path = sys.argv[1], sys.argv[2]
    import graph_sat as GS
    import symbreak
    P, B = 4, 11
    cnf, ids, V, cross = GS.build(P, B, None, True, False)
    evar = {}
    for u, v in cross:
        evar[ids.id(('e', u, v))] = frozenset((u, v))

    def ev(u, v):
        u, v = (u, v) if u < v else (v, u)
        return ids.id(('e', u, v))

    base = [tuple(c) for c in cnf.clauses]
    lexc = [tuple(c) for c in symbreak.clauses(P, ev, ids)]
    nb, nl = len(base), len(lexc)
    hdr1, c1 = read_cnf(B1CNF)
    hdr2, c2 = read_cnf(B2CNF)
    res = {'b1_header': hdr1, 'b1_clauses_read': len(c1), 'b2_header': hdr2, 'b2_clauses_read': len(c2),
           'n_base': nb, 'n_lex': nl, 'n_evars': len(evar), 'max_var_base_lex': max(abs(l) for c in base + lexc for l in c)}
    res['b1_base_match'] = c1[:nb] == base
    res['b1_lex_match'] = c1[nb:nb + nl] == lexc
    res['b1_b2_prefix_identical'] = c1[:nb + nl] == c2[:nb + nl]
    # any base/lex clause elsewhere? any unit clauses?
    res['b1_unit_clauses_total'] = sum(1 for c in c1 if len(c) == 1)
    res['b1_unit_clauses_in_prefix'] = sum(1 for c in c1[:nb + nl] if len(c) == 1)
    res['b1_max_var'] = max(abs(l) for c in c1 for l in c)
    rest = c1[nb + nl:]
    bad = []
    imgs = []
    for k, c in enumerate(rest):
        if not c or not all(l < 0 and -l in evar for l in c):
            bad.append(k)
            continue
        imgs.append(frozenset(evar[-l] for l in c))
    res['b1_rest_clauses'] = len(rest)
    res['b1_rest_non_negative_edge_clauses'] = len(bad)
    res['b1_rest_distinct_edge_sets'] = len(set(imgs))
    res['b1_rest_clause_len_dist'] = {str(L): sum(1 for c in rest if len(c) == L) for L in sorted({len(c) for c in rest})}

    st = json.load(open(STATE))['cores']
    sel = [k for k in range(len(st)) if os.path.exists(os.path.join(CERTDIR, f'P4_core{k:03d}.json'))]
    xs = json.load(open(X4))['cores']
    res['b1_selected_archived_cores'] = sel
    res['b1_n_selected'] = len(sel)
    res['b1_n_extra'] = len(xs)
    orb25 = set()
    per = {}
    for k in sel:
        o = orbit(st[k], P)
        per[f'P4_{k}'] = len(o)
        orb25 |= o
    orbx = set()
    for j, C in enumerate(xs):
        o = orbit(C, P)
        per[f'X4_{j}'] = len(o)
        orbx |= o
    res['orbit_sizes'] = per
    union = orb25 | orbx
    imgset = set(imgs)
    res['orbit_union_size'] = len(union)
    res['b1_images_equal_orbit_union'] = imgset == union
    res['b1_images_minus_union'] = len(imgset - union)
    res['union_minus_b1_images'] = len(union - imgset)
    res['sum_orbit_sizes'] = sum(per.values())
    res['x4_only_sets'] = len(orbx - orb25)
    # B2 overlap (informational)
    b2 = json.load(open(B2STATE))['cores']
    orbb2 = set()
    for C in b2:
        orbb2 |= orbit(C, P)
    res['b2_orbit_union_size'] = len(orbb2)
    res['b1_b2_orbit_intersection'] = len(orbb2 & union)
    res['b2_cores_whose_orbit_is_in_b1'] = sum(1 for C in b2 if orbit(C, P) <= union)
    # negative control CNF: drop clauses whose edge set is an image only of the X4 sets
    keep = list(c1[:nb + nl])
    dropped = 0
    for c in rest:
        s = frozenset(evar[-l] for l in c)
        if s in orbx and s not in orb25:
            dropped += 1
            continue
        keep.append(c)
    with gzip.open(neg_path, 'wt') as f:
        f.write(f'p cnf {hdr1[2]} {len(keep)}\n')
        for c in keep:
            f.write(' '.join(map(str, c)) + ' 0\n')
    res['negctl_dropped_clauses'] = dropped
    res['negctl_clauses'] = len(keep)
    with open(out_json, 'w') as f:
        json.dump(res, f, indent=1)
    print(json.dumps(res, indent=1))


if __name__ == '__main__':
    main()
