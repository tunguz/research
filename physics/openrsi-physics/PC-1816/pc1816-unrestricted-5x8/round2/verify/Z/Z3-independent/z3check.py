#!/usr/bin/env python3
"""Independent exact re-check of claim Z3 (track Z, phasecopy).

Written from scratch (shares no code with round2/phasecopy).  Arithmetic in
Q(w), w = exp(2 pi i/3), elements stored as (p, q) = p + q*w with Fractions,
w^2 = -1 - w, conj(w) = w^2.

Steps
 1. exact seeds: sqrt(k) * float seed entries rounded to Eisenstein integers
    (residual logged), columns checked pairwise orthogonal exactly;
 2. every Z6c configuration of attack/povm/families/data/cfg_eis.json rebuilt
    exactly from the definition in make_configs.py (STD + diag(1,z^e1,z^e2) O,
    z = exp(i pi/3) = 1 + w, (e1,e2) over the sorted cyclic subgroup of the
    name's generator) and compared vector by vector with the stored floats;
 3. dedup of repeated bases (exact ray-set equality, first occurrence kept);
 4. certificate checks with an independent method:
      H Hermitian (exact);
      PSD on a^perp: V = two explicit vectors spanning a^perp, C = V^dag H V,
        C11 >= 0, C22 >= 0, det C >= 0;
      positive definite: char-poly coefficients e1, e2, e3 > 0;
      dead: trace < 0.
    The cert's own seed columns are compared ray-wise with my exact seeds; the
    configuration used is MY rebuild (not the cert's columns).
 5. bookkeeping vs data/z6c_classes.json; members of each certified class
    checked exactly equivalent to the representative (monomial unitary over
    Q(w), optional complex conjugation, permutation of bases/outcomes) by an
    exact search of my own.
"""
import glob
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction as Fr

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
PC = os.path.join(ROOT, 'round2', 'phasecopy')
FAM = os.path.join(ROOT, 'attack', 'povm', 'families', 'data')
OUT = os.path.dirname(os.path.abspath(__file__))

# ---------------- Q(w) arithmetic ----------------
Z0 = (Fr(0), Fr(0))
Z1 = (Fr(1), Fr(0))


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def neg(x):
    return (-x[0], -x[1])


def mul(x, y):
    p1, q1 = x
    p2, q2 = y
    return (p1 * p2 - q1 * q2, p1 * q2 + q1 * p2 - q1 * q2)


def cj(x):
    return (x[0] - x[1], -x[1])


def nrm(x):  # |x|^2, a rational
    p, q = x
    return p * p - p * q + q * q


def isz(x):
    return x[0] == 0 and x[1] == 0


def eq(x, y):
    return x[0] == y[0] and x[1] == y[1]


def inv(x):
    n = nrm(x)
    c = cj(x)
    return (c[0] / n, c[1] / n)


def div(x, y):
    return mul(x, inv(y))


def realpart_if_real(x):
    assert x[1] == 0, 'not real: %r' % (x,)
    return x[0]


def tofloat(x):
    return complex(float(x[0]) - float(x[1]) / 2, float(x[1]) * math.sqrt(3) / 2)


def parse(e):
    return (Fr(e[0]), Fr(e[1]))


ZPOW = [Z1]
for _ in range(5):
    ZPOW.append(mul(ZPOW[-1], (Fr(1), Fr(1))))  # z = 1 + w = exp(i pi/3)
assert eq(mul(ZPOW[5], (Fr(1), Fr(1))), Z1)
assert eq(ZPOW[3], (Fr(-1), Fr(0)))


def vdot(a, b):  # a^dag b
    s = Z0
    for x, y in zip(a, b):
        s = add(s, mul(cj(x), y))
    return s


def parallel(u, v):
    for i, j in ((0, 1), (0, 2), (1, 2)):
        if not isz(sub(mul(u[i], v[j]), mul(u[j], v[i]))):
            return False
    return True


def is_hermitian(H):
    return all(eq(H[i][j], cj(H[j][i])) for i in range(3) for j in range(3))


def quad(H, u, v):  # u^dag H v
    s = Z0
    for i in range(3):
        if isz(u[i]):
            continue
        t = Z0
        for j in range(3):
            if isz(v[j]):
                continue
            t = add(t, mul(H[i][j], v[j]))
        s = add(s, mul(cj(u[i]), t))
    return s


def perp_basis(a):
    """two linearly independent vectors spanning a^perp = {v : a^dag v = 0}."""
    i = next(k for k in range(3) if not isz(a[k]))
    others = [k for k in range(3) if k != i]
    out = []
    for k in others:
        v = [Z0, Z0, Z0]
        # a^dag v = conj(a_i) v_i + conj(a_k) v_k = 0 with v_i = -conj(a_k), v_k = conj(a_i)
        v[i] = neg(cj(a[k]))
        v[k] = cj(a[i])
        out.append(v)
    assert isz(vdot(a, out[0])) and isz(vdot(a, out[1]))
    return out


def psd_on_perp(H, a):
    v1, v2 = perp_basis(a)
    c11 = realpart_if_real(quad(H, v1, v1))
    c22 = realpart_if_real(quad(H, v2, v2))
    c12 = quad(H, v1, v2)
    det = c11 * c22 - nrm(c12)
    return c11 >= 0 and c22 >= 0 and det >= 0


def charpoly_coeffs(M):
    e1 = add(add(M[0][0], M[1][1]), M[2][2])
    e2 = Z0
    for i, j in ((0, 1), (0, 2), (1, 2)):
        e2 = add(e2, sub(mul(M[i][i], M[j][j]), mul(M[i][j], M[j][i])))
    e3 = Z0
    for p in itertools.permutations(range(3)):
        sgn = 1
        for x in range(3):
            for y in range(x + 1, 3):
                if p[x] > p[y]:
                    sgn = -sgn
        t = mul(mul(M[0][p[0]], M[1][p[1]]), M[2][p[2]])
        e3 = add(e3, t if sgn > 0 else neg(t))
    return realpart_if_real(e1), realpart_if_real(e2), realpart_if_real(e3)


def posdef(M):
    assert is_hermitian(M)
    e1, e2, e3 = charpoly_coeffs(M)
    return e1 > 0 and e2 > 0 and e3 > 0, (e1, e2, e3)


# ---------------- seeds and configurations ----------------
def eis_of_norm(n):
    out = []
    R = int(2 * math.sqrt(n)) + 2
    for p in range(-R, R + 1):
        for q in range(-R, R + 1):
            if p * p - p * q + q * q == n:
                out.append((Fr(p), Fr(q)))
    return out


def round_eis(x):
    q = 2 * x.imag / math.sqrt(3)
    p = x.real + q / 2
    e = (Fr(round(p)), Fr(round(q)))
    return e, abs(tofloat(e) - x)


def exact_seed(s):
    """columns are rays: each float column (times sqrt(k)) is matched, up to a
    unimodular scalar, with a vector of Eisenstein integers."""
    k = s['k']
    rk = math.sqrt(k)
    M = [[complex(*z) for z in row] for row in s['matrix']]
    cols = []
    maxres = 0.0
    for j in range(3):
        x = [M[i][j] * rk for i in range(3)]
        i0 = next(i for i in range(3) if abs(x[i]) > 1e-6)
        n = round(abs(x[i0]) ** 2)
        assert abs(abs(x[i0]) ** 2 - n) < 1e-9
        best = None
        for e0 in eis_of_norm(n):
            lam = tofloat(e0) / x[i0]
            c = []
            res = 0.0
            for i in range(3):
                e, r = round_eis(lam * x[i])
                c.append(e)
                res = max(res, r)
            if best is None or res < best[0]:
                best = (res, c)
        assert best[0] < 1e-8, 'no Eisenstein rounding for seed column'
        maxres = max(maxres, best[0])
        cols.append(best[1])
    for j in range(3):
        assert realpart_if_real(vdot(cols[j], cols[j])) == k, 'column norm != k'
        for l in range(j + 1, 3):
            assert isz(vdot(cols[j], cols[l])), 'columns not orthogonal'
    return cols, maxres


STD = [[Z1 if i == k else Z0 for i in range(3)] for k in range(3)]


def full_config(cols, a, b, n=6):
    assert n == 6
    elems = sorted({((t * a) % n, (t * b) % n) for t in range(n)})
    bases = [STD]
    for e1, e2 in elems:
        d = [Z1, ZPOW[e1], ZPOW[e2]]
        bases.append([[mul(d[i], c[i]) for i in range(3)] for c in cols])
    return bases, elems


def same_basis(B, C):
    return all(any(parallel(u, v) for v in C) for u in B)


def dedup(bases):
    out = []
    for B in bases:
        if not any(same_basis(B, C) for C in out):
            out.append(B)
    return out


def parse_name(nm):
    tag, var = nm.split(':')
    seed = int(tag.split('_')[1])
    _, ab, o = var.split('_')
    return seed, int(ab[0]), int(ab[1]), int(o[1:])


# ---------------- exact equivalence search ----------------
def apply_perm_conj(bases, perm, conj):
    out = []
    for B in bases:
        nb = []
        for u in B:
            v = [u[perm[i]] for i in range(3)]  # (P u)_i = u_{perm[i]}
            if conj:
                v = [cj(t) for t in v]
            nb.append(v)
        out.append(nb)
    return out


def configs_equal(A, B):
    """A, B lists of distinct bases: equal as sets of ray sets."""
    if len(A) != len(B):
        return False
    used = [False] * len(B)
    for X in A:
        hit = False
        for j, Y in enumerate(B):
            if not used[j] and same_basis(X, Y):
                used[j] = True
                hit = True
                break
        if not hit:
            return False
    return True


def find_monomial_equiv(R, M):
    """exact search: conj in {F,T}, coordinate perm, diagonal D over Q(w) with
    |D_k| = 1 and D (P conj^c R) = M as sets of bases.  D is solved from an
    anchor ray pair (support components), unconstrained coordinates set to 1."""
    if len(R) != len(M):
        return None
    Mrays = [u for B in M for u in B]
    for conj in (False, True):
        for perm in itertools.permutations(range(3)):
            R2 = apply_perm_conj(R, perm, conj)
            R2rays = [u for B in R2 for u in B]
            # anchors: rays with >=2 nonzero coords, choose greedily to connect coordinates
            supp = lambda u: frozenset(k for k in range(3) if not isz(u[k]))
            cands = sorted(R2rays, key=lambda u: -len(supp(u)))
            anchors = []
            comp_cover = set()
            for u in cands:
                s = supp(u)
                if len(s) >= 2 and not s <= comp_cover:
                    anchors.append(u)
                    comp_cover |= s
            # try all assignments of anchors to M rays of same support
            options = []
            for u in anchors:
                options.append([v for v in Mrays if supp(v) == supp(u)])
            for choice in itertools.product(*options):
                # solve D: D_k u_k = lam v_k ; ratios D_k / D_ref
                D = [None, None, None]
                ok = True
                for u, v in zip(anchors, choice):
                    s = sorted(supp(u))
                    # scale so that D at an already fixed coordinate matches
                    fixed = [k for k in s if D[k] is not None]
                    rr = {k: div(v[k], u[k]) for k in s}
                    if fixed:
                        k0 = fixed[0]
                        lam = div(D[k0], rr[k0])
                    else:
                        lam = inv(rr[s[0]])
                    for k in s:
                        val = mul(lam, rr[k])
                        if D[k] is None:
                            D[k] = val
                        elif not eq(D[k], val):
                            ok = False
                if not ok:
                    continue
                D = [Z1 if x is None else x for x in D]
                if any(nrm(x) != 1 for x in D):
                    continue
                R3 = [[[mul(D[i], u[i]) for i in range(3)] for u in B] for B in R2]
                if configs_equal(R3, M):
                    return {'conj': conj, 'perm': list(perm),
                            'D': [[str(x[0]), str(x[1])] for x in D]}
    return None


# ---------------- certificate checks ----------------
def word_rays(bases, w):
    assert len(w) == len(bases), 'word length %d != m %d' % (len(w), len(bases))
    assert all(o in (0, 1, 2) for o in w)
    return [bases[x][o] for x, o in enumerate(w)]


def check_word_H(bases, w, H):
    if not is_hermitian(H):
        return False, 'not hermitian'
    for a in word_rays(bases, w):
        if not psd_on_perp(H, a):
            return False, 'not psd on a perp'
    return True, ''


def main():
    t0 = time.time()
    log = open(os.path.join(OUT, 'z3check.log'), 'w')

    def P(*a):
        s = ' '.join(str(x) for x in a)
        print(s, flush=True)
        log.write(s + '\n')
        log.flush()

    seeds = json.load(open(os.path.join(FAM, 'seeds_eis21.json')))
    exs = []
    for i, s in enumerate(seeds):
        cols, res = exact_seed(s)
        exs.append(cols)
        P('seed %2d k=%2d exact (max rounding residual %.2e)' % (i, s['k'], res))
    cfgs = json.load(open(os.path.join(FAM, 'cfg_eis.json')))
    z6 = [c for c in cfgs if ':Z6c_' in c['name']]
    P('Z6c configurations in cfg_eis.json:', len(z6))
    built = {}
    maxdev = 0.0
    for c in z6:
        seed, a, b, o = parse_name(c['name'])
        assert seed == c['seed_index']
        bases, elems = full_config(exs[seed], a, b)
        assert len(elems) == o
        assert len(bases) == len(c['alice']), (c['name'], len(bases), len(c['alice']))
        for B, Bf in zip(bases, c['alice']):
            for u, uf in zip(B, Bf):
                ue = [tofloat(t) for t in u]
                ne = math.sqrt(sum(abs(t) ** 2 for t in ue))
                vf = [complex(*t) for t in uf]
                nf = math.sqrt(sum(abs(t) ** 2 for t in vf))
                ip = abs(sum(x.conjugate() * y for x, y in zip(ue, vf)))
                maxdev = max(maxdev, abs(ip - ne * nf) / (ne * nf))
        built[c['name']] = dedup(bases)
    P('rebuilt all %d exactly; max |1-|cos|| vs stored floats = %.2e' % (len(z6), maxdev))
    assert maxdev < 1e-9

    classes = json.load(open(os.path.join(PC, 'data', 'z6c_classes.json')))
    allmem = [m for c in classes for m in c['members']]
    P('classes', len(classes), 'members', len(allmem), 'distinct', len(set(allmem)),
      'partition of Z6c names:', sorted(allmem) == sorted(c['name'] for c in z6))
    old = {c['class'] for c in classes if c['evaluated_monomial_equiv'] or c['evaluated_unitary_equiv']}
    P('old classes (evaluated_*_equiv nonempty):', len(old), 'new:', len(classes) - len(old))
    bycls = {c['class']: c for c in classes}
    for c in classes:
        assert c['rep'] in c['members']
        assert len(built[c['rep']]) == c['m'], (c['class'], len(built[c['rep']]), c['m'])

    results = {'wempty': {}, 'dead': {}}
    for kind in ('wempty', 'dead'):
        files = sorted(glob.glob(os.path.join(PC, 'certs', '%s_c*.json' % kind)))
        P('---', kind, len(files), 'files')
        for f in files:
            cert = json.load(open(f))
            cl = cert['class']
            entry = {'file': os.path.basename(f), 'class': cl, 'rep': cert['rep'], 'ok': False}
            try:
                assert cert['kind'] == kind
                C = bycls[cl]
                assert cert['rep'] == C['rep'] and sorted(cert['members']) == sorted(C['members'])
                assert cert['seed'] == C['seed'] and list(cert['gen']) == list(C['gen'])
                seed, a, b, o = parse_name(cert['rep'])
                assert seed == cert['seed'] and [a, b] == list(cert['gen'])
                # cert seed columns vs my exact seed (ray-wise)
                cc = [[(Fr(p), Fr(q)) for p, q in col] for col in cert['seed_columns_Zomega']]
                assert all(parallel(x, y) for x, y in zip(cc, exs[seed])), 'cert seed columns differ'
                bases = built[cert['rep']]
                assert len(bases) == cert['m']
                if kind == 'dead':
                    H = [[parse(e) for e in row] for row in cert['H']]
                    ok, why = check_word_H(bases, cert['word'], H)
                    trH = realpart_if_real(add(add(H[0][0], H[1][1]), H[2][2]))
                    entry['trH'] = float(trH)
                    ok = ok and trH < 0
                    entry['ok'] = ok
                    entry['why'] = why if why else ('' if ok else 'trace >= 0')
                else:
                    words = cert['words']
                    Hs = [[[parse(e) for e in row] for row in H] for H in cert['H']]
                    assert len(words) == len(Hs) > 0
                    ok = True
                    why = ''
                    for w, H in zip(words, Hs):
                        o1, why1 = check_word_H(bases, w, H)
                        if not o1:
                            ok = False
                            why = why1
                            break
                    S = [[Z0] * 3 for _ in range(3)]
                    for H in Hs:
                        S = [[sub(S[i][j], H[i][j]) for j in range(3)] for i in range(3)]
                    pd, coeffs = posdef(S)
                    entry['n_words'] = len(words)
                    entry['minus_sum_charpoly'] = [float(x) for x in coeffs]
                    ok = ok and pd
                    entry['ok'] = ok
                    entry['why'] = why if why else ('' if ok else 'not positive definite')
            except AssertionError as e:
                entry['why'] = 'assertion: %r' % (e,)
            results[kind][cl] = entry
            P('%-22s class %3d %-26s %s %s' % (entry['file'], cl, entry['rep'], 'OK' if entry['ok'] else 'FAIL', entry.get('why', '')))
        P(kind, 'passed %d of %d' % (sum(e['ok'] for e in results[kind].values()), len(files)))

    we = {c for c, e in results['wempty'].items() if e['ok']}
    de = {c for c, e in results['dead'].items() if e['ok']}
    P('wempty classes ok', len(we), ' new:', len(we - old), ' old:', len(we & old))
    P('dead classes ok', len(de), ' wempty subset of dead:', we <= de)
    P('old classes without wempty cert:', sorted(old - we), [bycls[c]['rep'] for c in sorted(old - we)])
    P('classes without dead cert:', sorted(set(bycls) - de))
    P('dead but not wempty:', sorted(de - we))

    # member equivalence for certified classes
    P('--- exact member equivalence (monomial unitary over Q(w), optional conj)')
    eqres = {}
    nfail = 0
    for cl in sorted(we | de):
        C = bycls[cl]
        R = built[C['rep']]
        out = {}
        for mname in C['members']:
            if mname == C['rep']:
                out[mname] = 'identity'
                continue
            mp = find_monomial_equiv(R, built[mname])
            out[mname] = mp
            if mp is None:
                nfail += 1
                P('class %d: member %s NOT found equivalent to rep %s' % (cl, mname, C['rep']))
        eqres[cl] = out
    P('member equivalence failures:', nfail, ' (classes checked: %d, members: %d)' % (
        len(eqres), sum(len(v) for v in eqres.values())))
    summ = {
        'claim': 'Z3',
        'n_z6c_configs': len(z6),
        'rebuild_max_dev': maxdev,
        'n_classes': len(classes),
        'n_old': len(old), 'n_new': len(classes) - len(old),
        'wempty_ok': len(we), 'wempty_files': len(results['wempty']),
        'wempty_new': len(we - old), 'wempty_old': len(we & old),
        'dead_ok': len(de), 'dead_files': len(results['dead']),
        'wempty_subset_dead': we <= de,
        'old_not_wempty': [bycls[c]['rep'] for c in sorted(old - we)],
        'member_equiv_failures': nfail,
        'seconds': time.time() - t0,
    }
    json.dump({'summary': summ, 'certs': {k: {str(c): e for c, e in v.items()} for k, v in results.items()},
               'member_equivalence': {str(k): v for k, v in eqres.items()}},
              open(os.path.join(OUT, 'z3check_results.json'), 'w'), indent=1)
    P(json.dumps(summ))


if __name__ == '__main__':
    main()
