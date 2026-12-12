#!/usr/bin/env python3
"""Independent re-check (verifier C5) of the claim that track M2's standalone checker check_coinc.py
rejects corrupted certificates.

* my_check: my own checker, written from the geometric meaning of the facts (not from check_coinc):
    REL(a,b,m): a^* K^m b = 0 (symmetric);  PROP(a,b,k): a = c K^k b, c != 0  (== PROP(b,a,-k)).
  It is deliberately MORE permissive than check_coinc where geometry allows (premise order free,
  eigen to any nonzero power, perp with premises in any order / either pair orientation), and it
  never accepts an underivable fact.  If check_coinc accepts a certificate that my_check rejects,
  that is a potential soundness bug of check_coinc and is reported.
* my own mutation kinds (different from mutation_test.py): vertex substitution, PROP orientation
  swap, rule renaming, fact deletion, fact moved after its dependants, perp j / pair corruption,
  setting fact across settings, base exponent change, coincidence moved into N, distinct-ray flag,
  forged noncoinc independence (j != 0 or pair not in N), contradiction rule switch, edge removed
  from the premise list, eigen exponent, premise reordering; plus BENIGN changes (adding a
  non-coincidence / an edge to the premises, swapping a REL's endpoints) that must be ACCEPTED.
usage: indep_mut.py DIR [DIR ...] --trials 3000 --seed 77 --out FILE
"""
import copy
import itertools
import json
import os
import random
import sys

TRACK = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
sys.path.insert(0, TRACK)
import check_coinc as CK  # noqa: E402  (object under test)


class No(Exception):
    pass


def T(v):
    if not (isinstance(v, (list, tuple)) and len(v) == 2 and all(type(t) is int for t in v)):
        raise No('vertex')
    return (v[0], v[1])


def my_check(cert):
    if cert.get('method') != 'combinatorial':
        raise No('method')
    if cert.get('assumptions', {}).get('distinct_rays'):
        raise No('distinct rays assumed')
    P = cert['P']
    if type(P) is not int or P < 1:
        raise No('P')
    ok_v = lambda v: 0 <= v[0] < P and 0 <= v[1] < 3

    def pairs(key):
        S = set()
        for p in cert.get(key, []):
            a, b = T(p[0]), T(p[1])
            if not (ok_v(a) and ok_v(b) and a[0] != b[0]):
                raise No(key)
            S.add(frozenset((a, b)))
        return S
    E, C, N = pairs('edges'), pairs('coincidences'), pairs('noncoincidences')
    if C & N:
        raise No('C and N intersect')
    rel = {}    # id -> (a, b, m)
    prp = {}    # id -> (a, b, k)
    order = []

    def rel_eq(r, a, b, m):
        return r[2] == m and {r[0], r[1]} == {a, b} and (r[0], r[1]) in ((a, b), (b, a))

    def prop_orients(p):
        return [(p[0], p[1], p[2]), (p[1], p[0], -p[2])]

    for f in cert['facts']:
        fid = f['id']
        if type(fid) is not int or fid in rel or fid in prp:
            raise No('id')
        prem = f['premises']
        for q in prem:
            if q not in rel and q not in prp:
                raise No(f'{fid}: premise not yet established')
        a, b = T(f['a']), T(f['b'])
        if not (ok_v(a) and ok_v(b)):
            raise No('range')
        rule = f['rule']
        if f['type'] == 'REL':
            m = f['m']
            if type(m) is not int:
                raise No('m')
            good = False
            if rule == 'setting':
                good = (a[0] == b[0] and a != b and m == 1)
            elif rule == 'edge':
                good = (frozenset((a, b)) in E and m == 0)
            elif rule == 'transfer':
                Ps = [prp[q] for q in prem if q in prp]
                Rs = [rel[q] for q in prem if q in rel]
                if len(prem) == 2 and len(Ps) == 1 and len(Rs) == 1:
                    for (x, y, k) in prop_orients(Ps[0]):          # x = c K^k y
                        r = Rs[0]
                        for (s, t) in ((r[0], r[1]), (r[1], r[0])):  # y^* K^q t = 0
                            if s == y:
                                # x^* K^(q-k) t = conj(c) y^* K^k K^(q-k) t = 0
                                if rel_eq((x, t, r[2] - k), a, b, m):
                                    good = True
            if not good:
                raise No(f'{fid}: REL {rule} not derivable')
            rel[fid] = (a, b, m)
        elif f['type'] == 'PROP':
            k = f['k']
            if type(k) is not int:
                raise No('k')
            if a == b and k == 0:
                raise No('trivial')
            good = False
            if rule == 'coinc':
                good = (frozenset((a, b)) in C and k == 0)
            elif rule == 'chain':
                if len(prem) == 2 and all(q in prp for q in prem):
                    for p1, p2 in ((prp[prem[0]], prp[prem[1]]), (prp[prem[1]], prp[prem[0]])):
                        for (x1, y1, k1) in prop_orients(p1):
                            for (x2, y2, k2) in prop_orients(p2):
                                if y1 == x2:
                                    for (s, t, kk) in prop_orients((x1, y2, k1 + k2)):
                                        if (s, t, kk) == (a, b, k):
                                            good = True
            elif rule == 'eigen':
                if len(prem) == 1 and prem[0] in prp:
                    p = prp[prem[0]]
                    good = (p[0] == p[1] == a == b and p[2] != 0 and k != 0)
            elif rule == 'perp':
                if len(prem) == 4 and all(q in rel for q in prem) and 'pair' in f:
                    j = f['j']
                    pb, pc = T(f['pair'][0]), T(f['pair'][1])
                    ind = f['indep']
                    Rs = [rel[q] for q in prem]
                    for perm in itertools.permutations(range(4)):
                        r1, r2, r3, r4 = (Rs[i] for i in perm)

                        def ex(r, x, y):
                            if (r[0], r[1]) in ((x, y), (y, x)):
                                return r[2]
                            return None
                        for (bb, cc, jj) in ((pb, pc, j), (pc, pb, -j)):
                            mm, nn, pp, qq = ex(r1, a, bb), ex(r2, a, cc), ex(r3, b, bb), ex(r4, b, cc)
                            if None in (mm, nn, pp, qq):
                                continue
                            # (K^mm a) is orthogonal to bb and K^(nn-mm) cc ; (K^pp b) likewise with qq-pp
                            if nn - mm != qq - pp:
                                continue
                            jx = nn - mm
                            if k != pp - mm:
                                continue
                            if bb == cc:
                                continue
                            indep = False
                            if ind.get('kind') == 'rel' and ind.get('fact') in rel:
                                r = rel[ind['fact']]
                                indep = {r[0], r[1]} == {bb, cc}
                            elif ind.get('kind') == 'noncoinc':
                                indep = (jx == 0 and frozenset((bb, cc)) in N)
                            if indep:
                                good = True
            if not good:
                raise No(f'{fid}: PROP {rule} not derivable')
            prp[fid] = (a, b, k)
        else:
            raise No('type')
        order.append(fid)
    c = cert['contradiction']
    if c['rule'] == 'positivity':
        if c.get('prop') not in prp or c.get('rel') not in rel:
            raise No('contradiction pointers')
        p, r = prp[c['prop']], rel[c['rel']]
        if {p[0], p[1]} != {r[0], r[1]}:
            raise No('positivity pair')
    elif c['rule'] == 'self_orthogonal':
        if c.get('fact') not in rel:
            raise No('pointer')
        r = rel[c['fact']]
        if r[0] != r[1]:
            raise No('self')
    elif c['rule'] == 'noncoinc':
        if c.get('fact') not in prp:
            raise No('pointer')
        p = prp[c['fact']]
        if not (p[2] == 0 and p[0] != p[1] and frozenset((p[0], p[1])) in N):
            raise No('noncoinc contradiction')
    else:
        raise No('rule')
    return True


def ck_accepts(cert):
    try:
        CK.check(cert)
        return True
    except (CK.Bad, KeyError, TypeError, ValueError, IndexError, AttributeError):
        return False


def my_accepts(cert):
    try:
        return my_check(cert)
    except (No, KeyError, TypeError, ValueError, IndexError, AttributeError):
        return False


KINDS = ['vertex', 'swap_prop', 'rule_name', 'delete_fact', 'move_late', 'perp_j', 'perp_pair_swap',
         'setting_cross', 'base_exp', 'coinc_to_N', 'distinct_flag', 'forge_noncoinc', 'contra_rule',
         'drop_used_edge', 'eigen_k', 'premise_reorder', 'premise_dup',
         'benign_addN', 'benign_addE', 'benign_rel_swap']


def mutate(cert, rng, kind):
    c = copy.deepcopy(cert)
    F = c['facts']
    P = c['P']
    rv = lambda: [rng.randrange(P), rng.randrange(3)]
    der = [f for f in F if f['rule'] not in ('setting', 'edge', 'coinc')]
    if kind == 'vertex':
        f = rng.choice(F)
        key = rng.choice(['a', 'b'])
        old = f[key]
        while True:
            nv = rv()
            if nv != old:
                break
        f[key] = nv
    elif kind == 'swap_prop':
        ps = [f for f in F if f['type'] == 'PROP' and f['k'] != 0 and f['a'] != f['b']]
        if not ps:
            return None
        f = rng.choice(ps)
        f['a'], f['b'] = f['b'], f['a']
    elif kind == 'rule_name':
        f = rng.choice(F)
        names = ['setting', 'edge', 'transfer'] if f['type'] == 'REL' else ['coinc', 'chain', 'eigen', 'perp']
        f['rule'] = rng.choice([n for n in names if n != f['rule']])
    elif kind == 'delete_fact':
        used = set()
        for f in F:
            used.update(f['premises'])
            if f.get('indep', {}).get('kind') == 'rel':
                used.add(f['indep']['fact'])
        ct = c['contradiction']
        used.update(v for k, v in ct.items() if k != 'rule')
        cand = [f for f in F if f['id'] in used]
        if not cand:
            return None
        F.remove(rng.choice(cand))
    elif kind == 'move_late':
        used_by = {}
        for i, f in enumerate(F):
            for q in f['premises']:
                used_by.setdefault(q, []).append(i)
        cand = [i for i, f in enumerate(F) if f['id'] in used_by]
        if not cand:
            return None
        i = rng.choice(cand)
        F.append(F.pop(i))
    elif kind == 'perp_j':
        ps = [f for f in F if f['rule'] == 'perp']
        if not ps:
            return None
        rng.choice(ps)['j'] += rng.choice([-1, 1])
    elif kind == 'perp_pair_swap':
        ps = [f for f in F if f['rule'] == 'perp']
        if not ps:
            return None
        f = rng.choice(ps)
        f['pair'] = [f['pair'][1], f['pair'][0]]
    elif kind == 'setting_cross':
        ss = [f for f in F if f['rule'] == 'setting']
        if not ss:
            return None
        f = rng.choice(ss)
        x = f['a'][0]
        f['b'] = [rng.choice([y for y in range(P) if y != x]), f['b'][1]]
    elif kind == 'base_exp':
        bs = [f for f in F if f['rule'] in ('setting', 'edge', 'coinc')]
        f = rng.choice(bs)
        key = 'm' if f['type'] == 'REL' else 'k'
        f[key] += rng.choice([-1, 1])
    elif kind == 'coinc_to_N':
        if not c.get('coincidences'):
            return None
        p = c['coincidences'].pop(rng.randrange(len(c['coincidences'])))
        c.setdefault('noncoincidences', []).append(p)
    elif kind == 'distinct_flag':
        c.setdefault('assumptions', {})['distinct_rays'] = True
    elif kind == 'forge_noncoinc':
        ps = [f for f in F if f['rule'] == 'perp' and not (f['j'] == 0 and f['indep']['kind'] == 'noncoinc')]
        if not ps:
            return None
        f = rng.choice(ps)
        f['indep'] = {'kind': 'noncoinc'}
        if f['j'] == 0:
            # make sure the pair is not listed in N (otherwise this would be legitimate)
            pr = {frozenset((tuple(f['pair'][0]), tuple(f['pair'][1])))}
            if any(frozenset((tuple(p[0]), tuple(p[1]))) in pr for p in c.get('noncoincidences', [])):
                return None
    elif kind == 'contra_rule':
        ct = c['contradiction']
        ids = [f['id'] for f in F]
        new = rng.choice([r for r in ('positivity', 'self_orthogonal', 'noncoinc') if r != ct['rule']])
        if new == 'positivity':
            c['contradiction'] = {'rule': new, 'prop': rng.choice(ids), 'rel': rng.choice(ids)}
        else:
            c['contradiction'] = {'rule': new, 'fact': rng.choice(ids)}
    elif kind == 'drop_used_edge':
        es = [f for f in F if f['rule'] == 'edge']
        if not es:
            return None
        f = rng.choice(es)
        pr = frozenset((tuple(f['a']), tuple(f['b'])))
        c['edges'] = [p for p in c['edges'] if frozenset((tuple(p[0]), tuple(p[1]))) != pr]
    elif kind == 'eigen_k':
        es = [f for f in F if f['rule'] == 'eigen']
        if not es:
            return None
        rng.choice(es)['k'] = rng.choice([0, 2, -1])
    elif kind == 'premise_reorder':
        ps = [f for f in F if len(f['premises']) >= 2]
        if not ps:
            return None
        f = rng.choice(ps)
        pr = f['premises'][:]
        while pr == f['premises'] and len(set(pr)) > 1:
            rng.shuffle(pr)
        f['premises'] = pr
    elif kind == 'premise_dup':
        ps = [f for f in F if len(f['premises']) >= 2 and len(set(f['premises'])) == len(f['premises'])]
        if not ps:
            return None
        f = rng.choice(ps)
        i, j = rng.sample(range(len(f['premises'])), 2)
        f['premises'][i] = f['premises'][j]
    elif kind == 'benign_addN':
        while True:
            u, v = rv(), rv()
            if u[0] != v[0]:
                break
        pr = frozenset((tuple(u), tuple(v)))
        if any(frozenset((tuple(p[0]), tuple(p[1]))) == pr for p in c.get('coincidences', [])):
            return None
        c.setdefault('noncoincidences', []).append([u, v])
    elif kind == 'benign_addE':
        while True:
            u, v = rv(), rv()
            if u[0] != v[0]:
                break
        c['edges'].append([u, v])
    elif kind == 'benign_rel_swap':
        rs = [f for f in F if f['type'] == 'REL']
        f = rng.choice(rs)
        f['a'], f['b'] = f['b'], f['a']
    return c


def main():
    args = sys.argv[1:]
    trials, seed, out = 3000, 77, None
    for flag in ('--trials', '--seed', '--out'):
        if flag in args:
            i = args.index(flag)
            val = args[i + 1]
            del args[i:i + 2]
            if flag == '--trials':
                trials = int(val)
            elif flag == '--seed':
                seed = int(val)
            else:
                out = val
    certs = []
    orig = {'ck_ok': 0, 'my_ok': 0, 'total': 0}
    for d in args:
        for fn in sorted(os.listdir(d)):
            if fn.endswith('.json'):
                cert = json.load(open(os.path.join(d, fn)))
                if cert.get('method') != 'combinatorial':
                    continue
                orig['total'] += 1
                orig['ck_ok'] += ck_accepts(cert)
                orig['my_ok'] += my_accepts(cert)
                certs.append(cert)
    rng = random.Random(seed)
    table = {}
    suspicious = []
    done = 0
    while done < trials:
        cert = rng.choice(certs)
        kind = rng.choice(KINDS)
        m = mutate(cert, rng, kind)
        if m is None:
            continue
        done += 1
        ck, my = ck_accepts(m), my_accepts(m)
        t = table.setdefault(kind, {'tried': 0, 'ck_reject': 0, 'my_reject': 0, 'ck_acc_my_rej': 0, 'ck_rej_my_acc': 0})
        t['tried'] += 1
        t['ck_reject'] += (not ck)
        t['my_reject'] += (not my)
        if ck and not my:
            t['ck_acc_my_rej'] += 1
            if len(suspicious) < 10:
                try:
                    my_check(m)
                except Exception as ex:      # noqa: BLE001
                    reason = str(ex)
                suspicious.append({'kind': kind, 'reason': reason, 'cert': m})
        if my and not ck:
            t['ck_rej_my_acc'] += 1
    res = {'certificates': len(certs), 'originals': orig, 'mutations': done, 'by_kind': table,
           'ck_accepted_but_my_checker_rejected': sum(t['ck_acc_my_rej'] for t in table.values()),
           'ck_rejected_but_my_checker_accepted': sum(t['ck_rej_my_acc'] for t in table.values()),
           'suspicious_examples': suspicious}
    print(json.dumps({k: v for k, v in res.items() if k != 'suspicious_examples'}, indent=1))
    if out:
        json.dump(res, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
