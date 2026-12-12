#!/usr/bin/env python3
"""Standalone soundness check of the closure clauses in a track-M1 CNF (standard library only).

It shares no code with closure_enc.py.  Every clause in the closure sections is decoded through
the variable map into signed semantic facts and matched against the clause schemas below; each
schema is valid for the semantic assignment of every realization, so the closure clauses remove
no realizable configuration.  Setting: K Hermitian positive definite (Schmidt rank 3); every
setting x is a K-orthonormal basis X_{x,0..2}; an edge (u,v) means u^* v = 0.

Semantics of the variables (by name):
  e(u,v) = R(u,v,0)  for u, v in different settings      R(a,b,m): a^* K^m b = 0   (a != b)
  P(a,b,k): a = lam K^k b, lam != 0  (stored with a < b)   E(a): K a = mu a
  I(b,c): b^* K^r c = 0 for some integer r                 H(a,m,b,c,j): R(a,b,m) and R(a,c,m+j)
Schemas and proofs (lam, mu nonzero; K^n positive definite for every integer n):
  set      R(X_i,X_j,1), i != j: K-orthonormality.
  pos      -P(a,b,k) | -R(a,b,m): a^*K^m b = conj(lam) b^*K^(k+m) b != 0.
  trans    -P(a,b,k) | -R(b,c,q) | R(a,c,q-k), c not in {a,b}: a^*K^(q-k)c = conj(lam) b^*K^q c.
  chain    -P(a,b,k) | -P(b,c,l) | P(a,c,k+l), a,b,c distinct: a = lam mu K^(k+l) c.
  chaineig -P(a,b,k) | -P(a,b,k') | E(z), k != k', z in {a,b}: K^k b ~ K^k' b, so b is an eigenvector
           of K^(k'-k), hence of K (t -> t^n is injective on t > 0); then a ~ b too.
  eigR     -E(b) | -R(b,c,q) | R(b,c,q'): b^*K^q c = mu^q b^*c.
  eigP     -E(z) | -P(a,b,k) | P(a,b,k')  and  -E(z) | -P(a,b,k) | E(w), {z,w} = {a,b}:
           an eigenvector z is proportional to the other endpoint, and K^n z ~ z.
  pole     -R(d,X_i,p) | -R(d,X_l,p) | P(d,X_k,1-p)   ({i,l,k} = {0,1,2}, d not in {X_i,X_l,X_k}),
           or ... | E(X_k) when d = X_k, p != 1: K^p d and K X_k are both orthogonal to the linearly
           independent X_i, X_l, so K^p d = lam K X_k.
  ind      -R(b,c,r) | I(b,c).
  hdef     -R(a,b,m) | -R(a,c,m+j) | H(a,m,b,c,j).
  perp     -H(a,m,b,c,j) | -H(d,p,b,c,j) [| -I(b,c)] | P(a,d,p-m)  (E(a) if a = d), with a, d not in
           {b,c}: K^m a and K^p d are orthogonal to b and K^j c, which are linearly independent:
           b, c in one setting (b = lam K^j c would give b^*K c != 0), or I(b,c) (b = lam K^j c would
           give b^*K^r c = conj(lam) c^*K^(j+r) c != 0), or j = 0 and distinct rays [flagged].
  dr       -P(a,b,0), a, b in different settings [distinct rays, flagged].

usage: check_closure_cnf.py NAME   (reads NAME.cnf.gz, NAME.varmap.json.gz, NAME.sections.json)
"""
import gzip
import json
import sys


def vt(x):
    return tuple(vt(y) for y in x) if isinstance(x, list) else x


class Bad(Exception):
    pass


def need(c, msg):
    if not c:
        raise Bad(msg)


def fact(obj):
    """Normalise a variable object to a semantic fact tuple."""
    k = obj[0]
    if k == 'e':
        u, v = vt(obj[1]), vt(obj[2])
        need(u[0] != v[0] and u < v, f'bad edge {obj}')
        return ('R', u, v, 0)
    if k == 'R':
        a, b, m = vt(obj[1]), vt(obj[2]), obj[3]
        need(a < b, f'R not canonical {obj}')
        need(m != 0 or a[0] == b[0], f'cross-setting R(.,.,0) must be an edge variable {obj}')
        return ('R', a, b, m)
    if k == 'P':
        a, b, kk = vt(obj[1]), vt(obj[2]), obj[3]
        need(a < b, f'P not canonical {obj}')
        return ('P', a, b, kk)
    if k == 'E':
        return ('E', vt(obj[1]))
    if k == 'I':
        b, c = vt(obj[1]), vt(obj[2])
        need(b < c and b[0] != c[0], f'bad I {obj}')
        return ('I', b, c)
    if k == 'H':
        return ('H', vt(obj[1]), obj[2], vt(obj[3]), vt(obj[4]), obj[5])
    raise Bad(f'unexpected variable kind {obj}')


def R_has(f, a, b, m):
    """f is ('R', x, y, n): does it say a^*K^m b = 0 (symmetric)?"""
    return f[0] == 'R' and f[3] == m and {f[1], f[2]} == {a, b}


def P_orients(f):
    """('P', a, b, k) -> both readings (x, y, k): x = lam K^k y."""
    _, a, b, k = f
    return [(a, b, k), (b, a, -k)]


def R_pair(f):
    return {f[1], f[2]}


def classify(cl, distinct_ok):
    neg = [f for s, f in cl if s < 0]
    pos = [f for s, f in cl if s > 0]
    kinds = sorted(f[0] for f in neg), sorted(f[0] for f in pos)
    # set
    if not neg and len(pos) == 1 and pos[0][0] == 'R':
        _, a, b, m = pos[0]
        need(a[0] == b[0] and a != b and m == 1, f'bad set clause {cl}')
        return 'set'
    # dr
    if not pos and len(neg) == 1 and neg[0][0] == 'P':
        _, a, b, k = neg[0]
        need(distinct_ok and k == 0 and a[0] != b[0], f'bad dr clause {cl}')
        return 'dr'
    # pos
    if not pos and kinds[0] == ['P', 'R']:
        p = [f for f in neg if f[0] == 'P'][0]
        r = [f for f in neg if f[0] == 'R'][0]
        need({p[1], p[2]} == R_pair(r), f'bad pos clause {cl}')
        return 'pos'
    if len(pos) != 1:
        raise Bad(f'unrecognised clause {cl}')
    c0 = pos[0]
    # trans: -P, -R, +R
    if kinds == (['P', 'R'], ['R']):
        p = [f for f in neg if f[0] == 'P'][0]
        r = [f for f in neg if f[0] == 'R'][0]
        for a, b, k in P_orients(p):
            if b not in R_pair(r):
                continue
            c = (R_pair(r) - {b}).pop()
            q = r[3]
            if c in (a, b):
                continue
            if R_has(c0, a, c, q - k):
                return 'trans'
        raise Bad(f'bad trans clause {cl}')
    # chain: -P, -P, +P
    if kinds == (['P', 'P'], ['P']):
        p1, p2 = [f for f in neg]
        if {p1[1], p1[2]} == {p2[1], p2[2]}:
            raise Bad(f'chain on one pair {cl}')
        for a, b, k in P_orients(p1):
            for b2, c, l in P_orients(p2):
                if b2 != b or len({a, b, c}) != 3:
                    continue
                for x, y, n in P_orients(c0):
                    if (x, y, n) == (a, c, k + l):
                        return 'chain'
        raise Bad(f'bad chain clause {cl}')
    # chaineig: -P, -P (same pair, different k), +E
    if kinds == (['P', 'P'], ['E']):
        p1, p2 = neg
        need(p1[1:3] == p2[1:3] and p1[3] != p2[3] and c0[1] in p1[1:3], f'bad chaineig {cl}')
        return 'chaineig'
    # eigR: -E, -R, +R
    if kinds == (['E', 'R'], ['R']):
        e = [f for f in neg if f[0] == 'E'][0]
        r = [f for f in neg if f[0] == 'R'][0]
        need(e[1] in R_pair(r) and R_pair(c0) == R_pair(r) and c0[3] != r[3], f'bad eigR {cl}')
        return 'eigR'
    # eigP: -E, -P, +P  or  -E, -P, +E
    if kinds == (['E', 'P'], ['P']):
        e = [f for f in neg if f[0] == 'E'][0]
        p = [f for f in neg if f[0] == 'P'][0]
        need(e[1] in p[1:3] and c0[1:3] == p[1:3] and c0[3] != p[3], f'bad eigP {cl}')
        return 'eigP'
    if kinds == (['E', 'P'], ['E']):
        e = [f for f in neg if f[0] == 'E'][0]
        p = [f for f in neg if f[0] == 'P'][0]
        need(e[1] in p[1:3] and c0[1] in p[1:3] and c0[1] != e[1], f'bad eigP-E {cl}')
        return 'eigP'
    # pole: -R, -R, +P  or  -R, -R, +E
    if kinds == (['R', 'R'], ['P']) or kinds == (['R', 'R'], ['E']):
        r1, r2 = neg
        need(r1[3] == r2[3], f'pole exponents differ {cl}')
        p = r1[3]
        common = R_pair(r1) & R_pair(r2)
        need(len(common) == 1, f'pole without common vertex {cl}')
        d = common.pop()
        xi = (R_pair(r1) - {d}).pop()
        xl = (R_pair(r2) - {d}).pop()
        need(xi[0] == xl[0] and xi != xl, f'pole: not two outcomes of one setting {cl}')
        xk = (xi[0], ({0, 1, 2} - {xi[1], xl[1]}).pop())
        if c0[0] == 'E':
            need(d == xk and c0[1] == xk and p != 1, f'bad pole-E {cl}')
            return 'pole'
        need(d not in (xi, xl, xk), f'bad pole vertex {cl}')
        ok = any((x, y, n) == (d, xk, 1 - p) for x, y, n in P_orients(c0))
        need(ok, f'bad pole conclusion {cl}')
        return 'pole'
    # ind: -R, +I
    if kinds == (['R'], ['I']):
        r = neg[0]
        need(R_pair(r) == {c0[1], c0[2]}, f'bad ind {cl}')
        return 'ind'
    # hdef: -R, -R, +H
    if kinds == (['R', 'R'], ['H']):
        _, a, m, b, c, j = c0
        need(len({a, b, c}) == 3, f'hdef vertices {cl}')
        want1 = [f for f in neg if R_has(f, a, b, m)]
        want2 = [f for f in neg if R_has(f, a, c, m + j)]
        need(want1 and want2 and want1[0] is not want2[0], f'bad hdef {cl}')
        return 'hdef'
    # perp: -H, -H, [-I], +P / +E
    if sorted(f[0] for f in neg if f[0] == 'H') == ['H', 'H'] and kinds[1] in (['P'], ['E']):
        hs = [f for f in neg if f[0] == 'H']
        isx = [f for f in neg if f[0] == 'I']
        need(len(neg) == len(hs) + len(isx) and len(isx) <= 1, f'perp: extra literals {cl}')
        (_, a, m, b, c, j), (_, d, p, b2, c2, j2) = hs
        need((b, c, j) == (b2, c2, j2) and b != c, f'perp: different classes {cl}')
        need(a not in (b, c) and d not in (b, c) and (a, m) != (d, p), f'perp: bad members {cl}')
        if b[0] == c[0]:
            flag = 'same-setting'
        elif isx:
            need({isx[0][1], isx[0][2]} == {b, c}, f'perp: I on wrong pair {cl}')
            flag = 'I'
        else:
            need(distinct_ok and j == 0, f'perp: no independence witness {cl}')
            flag = 'distinct'
        if a == d:
            need(c0 == ('E', a), f'perp: bad E conclusion {cl}')
        else:
            ok = any((x, y, n) == (a, d, p - m) for x, y, n in P_orients(c0)) if c0[0] == 'P' else False
            need(ok, f'perp: bad P conclusion {cl}')
        return 'perp' + ('(distinct)' if flag == 'distinct' else '')
    raise Bad(f'unrecognised clause {cl}')


def check_coinc(sec, cl, vm):
    """Model clauses of coincident_model.py that mention closure variables.
    coinc:c4   -e(p,q) | -e(q,r) | -e(r,s) | -e(s,p) | P(p,r,0) | P(q,s,0)   (4-cycle of cross edges):
               p and r are orthogonal to q and s; if q, s are not parallel their common perpendicular is a
               line, so p ~ r; otherwise q ~ s.
    coinc:zdef -z(u,v) | P(u,v,0)   (z(u,v) is defined as served(v) and u ~ v)."""
    objs = [(1 if l > 0 else -1, vt(vm[abs(l)])) for l in cl]
    if sec == 'coinc:zdef':
        need(len(objs) == 2, f'zdef length {cl}')
        (s1, o1), (s2, o2) = sorted(objs, key=lambda t: t[1][0] != 'z')
        need(s1 < 0 and o1[0] == 'z' and s2 > 0 and o2[0] == 'P' and o2[3] == 0
             and {o2[1], o2[2]} == {o1[1], o1[2]}, f'bad zdef {cl}')
        return 'coinc:zdef'
    if sec == 'coinc:c4':
        es = [o for sg, o in objs if sg < 0 and o[0] == 'e']
        ps = [o for sg, o in objs if sg > 0 and o[0] == 'P']
        need(len(es) == 4 and len(ps) == 2 and len(objs) == 6, f'c4 shape {cl}')
        need(all(o[3] == 0 for o in ps), f'c4 P exponent {cl}')
        adj = {}
        for o in es:
            u, v = o[1], o[2]
            need(u[0] != v[0], f'c4 same-setting edge {cl}')
            adj.setdefault(u, set()).add(v)
            adj.setdefault(v, set()).add(u)
        need(len(adj) == 4 and all(len(x) == 2 for x in adj.values()), f'c4 not a 4-cycle {cl}')
        diag = set()
        for u in adj:
            for w in adj:
                if u < w and w not in adj[u]:
                    diag.add((u, w))
        need(diag == {(o[1], o[2]) for o in ps}, f'c4 conclusions are not the diagonals {cl}')
        return 'coinc:c4'
    raise Bad(f'unknown coinc section {sec}')


def main(argv):
    name = argv[1]
    distinct_ok = '--no-distinct' not in argv
    sections = json.load(open(name + '.sections.json'))
    vm = json.load(gzip.open(name + '.varmap.json.gz', 'rt'))
    vm = {int(k): v for k, v in vm.items()}
    clauses = []
    with gzip.open(name + '.cnf.gz', 'rt') as f:
        cur = []
        for line in f:
            if line[0] in 'cp':
                continue
            for t in line.split():
                x = int(t)
                if x == 0:
                    clauses.append(cur)
                    cur = []
                else:
                    cur.append(x)
    need(sum(n for _, n in sections) == len(clauses), 'section sizes do not add up')
    pos = 0
    counts = {}
    nclos = 0
    for sec, n in sections:
        if sec.startswith('closure:'):
            for cl in clauses[pos:pos + n]:
                dec = [(1 if l > 0 else -1, fact(vm[abs(l)])) for l in cl]
                need(len({f for _, f in dec}) == len(dec), f'repeated variable {cl}')
                kind = classify(dec, distinct_ok)
                counts[kind] = counts.get(kind, 0) + 1
                nclos += 1
        elif sec.startswith('coinc:'):
            for cl in clauses[pos:pos + n]:
                kind = check_coinc(sec, cl, vm)
                counts[kind] = counts.get(kind, 0) + 1
        pos += n
    # auxiliary H / I / P / E / non-edge R variables must not occur outside the closure sections
    aux_kinds = {'R', 'P', 'E', 'I', 'H'}
    pos = 0
    leaks = 0
    for sec, n in sections:
        if not sec.startswith('closure:') and not sec.startswith('coinc:'):
            for cl in clauses[pos:pos + n]:
                for l in cl:
                    o = vm.get(abs(l))
                    if o is not None and isinstance(o[0], str) and o[0] in aux_kinds:
                        leaks += 1
        pos += n
    need(leaks == 0, f'{leaks} closure variables occur outside the closure sections')
    print(json.dumps({'closure_clauses_checked': nclos, 'by_schema': counts, 'aux_leaks': leaks,
                      'distinct_ray_schemas_allowed': distinct_ok}))
    print('ALL CLOSURE CLAUSES ARE INSTANCES OF VALID SCHEMAS')


if __name__ == '__main__':
    try:
        main(sys.argv)
    except Bad as ex:
        print('FAIL:', ex)
        sys.exit(1)
