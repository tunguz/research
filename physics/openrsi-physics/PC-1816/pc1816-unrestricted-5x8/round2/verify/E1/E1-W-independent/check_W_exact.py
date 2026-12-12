#!/usr/bin/env python3
"""Independent exact re-check of claim E1-W (W = {I/3} for E57 bases
[10,11,12,14,16,19]).  Standard library only (fractions).  Written from
scratch; it reads only the certificate DATA (cert_W.json, cert_member.json).

Field: Q(sqrt(-3)) elements stored as (p, q) = p + q*sqrt(-3), p, q Fractions.
zeta = exp(2 pi i/6) = (1 + sqrt(-3))/2.

Steps
 1. Rebuild the E57 library from its definition (entries in {0} u 6th roots
    of unity, rays deduplicated in itertools.product order, bases = mutually
    orthogonal ray triples i<j<k in lexicographic order) and compare bases
    [10,11,12,14,16,19] with the certificate bases.
 2. Part (a): for each of the 18 duals H_w: Hermitian traceless, compression to
    every plane a-perp (a = ray of w) PSD.  Both ray conventions (u, conj u) are
    tested; one convention must work for all 18.  Weighted sum = 0 with c > 0;
    rank over Q of the 18 coordinate vectors = 8.
 3. Orbit check: stabilizer of the 6-basis set in the monomial(6th roots) x
    conjugation group, orbit of the word (0,...,0), number of word orbits.
 4. Part (b): for each of the 729 words: terms c v v^dag with c > 0, every v
    orthogonal to some ray of the word (one convention per word), sum = I.
"""
import itertools
import json
import sys
import time
from fractions import Fraction as Fr

T0 = time.time()
LOG = []


def log(*a):
    s = ' '.join(str(x) for x in a)
    print(s, flush=True)
    LOG.append(s)


# ---------------- field Q(sqrt(-3)) ----------------
ZERO = (Fr(0), Fr(0))
ONE = (Fr(1), Fr(0))


def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def mul(x, y):
    return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def cj(x):
    return (x[0], -x[1])


def nrm(x):  # |x|^2, rational
    return x[0] * x[0] + 3 * x[1] * x[1]


def inv(x):
    n = nrm(x)
    assert n != 0
    return (x[0] / n, -x[1] / n)


def iszero(x):
    return x[0] == 0 and x[1] == 0


ZETA = (Fr(1, 2), Fr(1, 2))
ZP = [ONE]
for _ in range(5):
    ZP.append(mul(ZP[-1], ZETA))
assert mul(ZP[5], ZETA) == ONE, 'zeta^6 != 1'
assert add(add(ONE, ZP[2]), ZP[4]) == ZERO


def zpow(e):
    return ZP[e % 6]


def vec_from_exps(ex):
    return [ZERO if e is None else zpow(e) for e in ex]


def herm_ip(a, b):  # a^dagger b
    s = ZERO
    for x, y in zip(a, b):
        s = add(s, mul(cj(x), y))
    return s


def vconj(v):
    return [cj(x) for x in v]


# ---------------- step 1: E57 library ----------------
def canon(ex):
    """canonical exponent form of the ray spanned by a vector with entries
    in {0} u <zeta>: divide by first nonzero entry."""
    f = next(e for e in ex if e is not None)
    return tuple(None if e is None else (e - f) % 6 for e in ex)


def build_e57():
    vals = [None] + list(range(6))
    rays, seen = [], {}
    for ex in itertools.product(vals, repeat=3):
        if all(e is None for e in ex):
            continue
        c = canon(ex)
        if c not in seen:
            seen[c] = len(rays)
            rays.append(ex)          # first occurrence representative
    vecs = [vec_from_exps(r) for r in rays]
    n = len(vecs)
    orth = [[iszero(herm_ip(vecs[i], vecs[j])) for j in range(n)] for i in range(n)]
    bases = []
    for i in range(n):
        for j in range(i + 1, n):
            if not orth[i][j]:
                continue
            for k in range(j + 1, n):
                if orth[i][k] and orth[j][k]:
                    bases.append((i, j, k))
    return rays, vecs, bases, seen


def same_ray(u, v):
    # proportional: u x v = 0 componentwise (2x2 minors)
    for i in range(3):
        for j in range(i + 1, 3):
            if not iszero(sub(mul(u[i], v[j]), mul(u[j], v[i]))):
                return False
    return any(not iszero(x) for x in u) and any(not iszero(x) for x in v)


# ---------------- helpers for planes ----------------
def plane_basis(a):
    """two vectors spanning {v : a^dagger v = 0}"""
    ca = vconj(a)  # row a^dagger has entries conj(a_i)
    p = next(i for i in range(3) if not iszero(ca[i]))
    others = [i for i in range(3) if i != p]
    out = []
    ip = inv(ca[p])
    for o in others:
        v = [ZERO, ZERO, ZERO]
        v[o] = ONE
        v[p] = mul((-ca[o][0], -ca[o][1]), ip)
        assert iszero(herm_ip(a, v))
        out.append(v)
    return out


def matvec(H, v):
    return [add(add(mul(H[i][0], v[0]), mul(H[i][1], v[1])), mul(H[i][2], v[2])) for i in range(3)]


def compress_psd(H, a):
    b = plane_basis(a)
    M = [[herm_ip(b[k], matvec(H, b[l])) for l in range(2)] for k in range(2)]
    assert M[0][0][1] == 0 and M[1][1][1] == 0 and M[0][1] == cj(M[1][0])
    m00, m11 = M[0][0][0], M[1][1][0]
    det = m00 * m11 - nrm(M[0][1])
    return (m00 >= 0 and m11 >= 0 and det >= 0), (m00, m11, det)


def H_from_cert(h):
    h = [Fr(x) for x in h]
    d = [(h[0], Fr(0)), (h[1], Fr(0)), (h[2], Fr(0))]
    o01 = (h[3], h[4]); o02 = (h[5], h[6]); o12 = (h[7], h[8])
    return [[d[0], o01, o02], [cj(o01), d[1], o12], [cj(o02), cj(o12), d[2]]]


def main(cert_dir):
    res = {}
    rays, vecs, bases, seen = build_e57()
    log('E57 rebuilt: rays', len(rays), 'bases', len(bases))
    res['e57_rays'] = len(rays)
    res['e57_bases'] = len(bases)
    assert len(rays) == 57 and len(bases) == 22

    cw = json.load(open(cert_dir + '/cert_W.json'))
    cm = json.load(open(cert_dir + '/cert_member.json'))
    idx = [10, 11, 12, 14, 16, 19]
    assert cw['basis_library_indices'] == idx and cm['basis_library_indices'] == idx
    assert cw['bases'] == cm['bases']
    cb = [[vec_from_exps(v) for v in B] for B in cw['bases']]
    match_sets, match_order = True, True
    for k, b in enumerate(idx):
        lib = [vecs[r] for r in bases[b]]
        for pos in range(3):
            if not same_ray(cb[k][pos], lib[pos]):
                match_order = False
        for v in cb[k]:
            if not any(same_ray(v, w) for w in lib):
                match_sets = False
    log('cert bases == library bases [10,11,12,14,16,19] as ray sets:', match_sets,
        '; same ray order within each basis:', match_order)
    res['bases_match_library_sets'] = match_sets
    res['bases_match_library_order'] = match_order
    # orthogonality of each cert basis
    ok_orth = all(iszero(herm_ip(B[i], B[j])) for B in cb for i in range(3) for j in range(i + 1, 3))
    log('each certificate basis orthogonal (exact):', ok_orth)
    res['bases_orthogonal'] = ok_orth
    # no two rays equal across bases (distinct rays)
    allr = [v for B in cb for v in B]
    nd = sum(1 for i in range(18) for j in range(i + 1, 18) if same_ray(allr[i], allr[j]))
    log('coincident ray pairs among the 18 Alice rays:', nd)

    # ---------------- step 2: part (a) ----------------
    tight = cw['tight']
    words_a = [tuple(t['word']) for t in tight]
    assert len(words_a) == 18 and len(set(words_a)) == 18
    assert all(len(w) == 6 and all(x in (0, 1, 2) for x in w) for w in words_a)
    Hs = [H_from_cert(t['H']) for t in tight]
    cs = [Fr(t['c']) for t in tight]
    trace_ok = all(add(add(H[0][0], H[1][1]), H[2][2]) == ZERO for H in Hs)
    log('all 18 duals traceless:', trace_ok)
    res['a_traceless'] = trace_ok
    conv_ok = {}
    detail = {}
    for conv in ('u', 'conj_u'):
        allok = True
        mins = []
        for w, H in zip(words_a, Hs):
            for k in range(6):
                a = cb[k][w[k]]
                if conv == 'conj_u':
                    a = vconj(a)
                ok, (m00, m11, det) = compress_psd(H, a)
                mins.append(min(m00, m11, det))
                if not ok:
                    allok = False
        conv_ok[conv] = allok
        detail[conv] = {'min_entry_or_det': str(min(mins)),
                        'n_planes_with_det0': sum(1 for x in mins if x == 0)}
        log('PSD on all 108 planes, convention', conv, ':', allok, detail[conv])
    res['a_psd_convention_u'] = conv_ok['u']
    res['a_psd_convention_conj_u'] = conv_ok['conj_u']
    res['a_psd_detail'] = detail
    # weighted sum
    cpos = all(c > 0 for c in cs)
    S = [[ZERO] * 3 for _ in range(3)]
    for c, H in zip(cs, Hs):
        for i in range(3):
            for j in range(3):
                S[i][j] = add(S[i][j], (c * H[i][j][0], c * H[i][j][1]))
    sum0 = all(S[i][j] == ZERO for i in range(3) for j in range(3))
    log('weights positive:', cpos, 'weights:', sorted(set(str(c) for c in cs)),
        '; weighted sum == 0 exactly:', sum0)
    res['a_weights_positive'] = cpos
    res['a_weighted_sum_zero'] = sum0
    # rank over Q
    rows = [[Fr(x) for x in t['H']] for t in tight]
    rk = 0
    M = [r[:] for r in rows]
    ncol = 9
    for col in range(ncol):
        piv = next((r for r in range(rk, len(M)) if M[r][col] != 0), None)
        if piv is None:
            continue
        M[rk], M[piv] = M[piv], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][col] != 0:
                f = M[r][col] / M[rk][col]
                M[r] = [x - f * y for x, y in zip(M[r], M[rk])]
        rk += 1
    log('rank over Q of the 18 dual coordinate vectors (in R^9, traceless => <= 8):', rk)
    res['a_rank'] = rk
    part_a = trace_ok and (conv_ok['u'] or conv_ok['conj_u']) and cpos and sum0 and rk == 8
    res['part_a_pass'] = part_a
    log('PART (a) PASS:', part_a)

    # ---------------- step 3: orbit / stabilizer ----------------
    # group: v -> D P v (D diag 6th-root phases, P permutation), optional conj.
    ray_of = {}
    for i, r in enumerate(rays):
        ray_of[canon(r)] = i

    def act_exps(ex, perm, ph, conj):
        out = [None, None, None]
        for i in range(3):
            e = ex[perm[i]]
            if e is not None:
                e = (e + ph[i]) % 6
                if conj:
                    e = (-e) % 6
            out[i] = e
        return tuple(out)

    basis_index = {tuple(sorted(b)): n for n, b in enumerate(bases)}
    Sset = set(idx)
    stab = []
    rayperms = set()
    for perm in itertools.permutations(range(3)):
        for ph in itertools.product(range(6), repeat=3):
            if ph[0] != 0:
                continue  # mod global phase
            for conj in (False, True):
                rp = tuple(ray_of[canon(act_exps(r, perm, ph, conj))] for r in rays)
                rayperms.add(rp)
                bimg = [basis_index[tuple(sorted(rp[x] for x in b))] for b in bases]
                if set(bimg[b] for b in idx) == Sset:
                    stab.append((rp, bimg))
    log('group size (distinct ray permutations):', len(rayperms), '; stabilizer of the 6-set:', len(stab))
    res['group_size'] = len(rayperms)
    res['stabilizer_size'] = len(stab)
    # action on words: word w (positions in cert basis order = library order)
    pos_in = {}
    for k, b in enumerate(idx):
        for p, r in enumerate(bases[b]):
            pos_in[r] = (k, p)

    def act_word(w, g):
        rp, bimg = g
        out = [None] * 6
        for k, b in enumerate(idx):
            r = bases[b][w[k]]
            k2, p2 = pos_in[rp[r]]
            out[k2] = p2
        return tuple(out)

    allwords = list(itertools.product(range(3), repeat=6))
    orbit_of = {}
    orbits = []
    for w in allwords:
        if w in orbit_of:
            continue
        orb = {act_word(w, g) for g in stab}
        for x in orb:
            orbit_of[x] = len(orbits)
        orbits.append(sorted(orb))
    o0 = orbits[orbit_of[(0,) * 6]]
    same = (set(o0) == set(words_a)) if match_order else None
    log('word orbits under stabilizer:', len(orbits), '; orbit sizes:',
        sorted(len(o) for o in orbits))
    log('orbit of (0,...,0) has', len(o0), 'words; equals the 18 cert words:', same)
    res['n_word_orbits'] = len(orbits)
    res['orbit0_size'] = len(o0)
    res['orbit0_equals_cert_words'] = same
    o1 = orbits[orbit_of[(0, 0, 0, 1, 0, 0)]]
    res['orbit_000100_size'] = len(o1)

    # ---------------- step 4: part (b) ----------------
    wl = cm['words']
    words_b = [tuple(x['word']) for x in wl]
    cover = (len(words_b) == 729 and set(words_b) == set(allwords))
    log('membership cert covers all 729 words exactly once:', cover)
    res['b_all_words_once'] = cover
    nfail = 0
    conv_count = {'u': 0, 'conj_u': 0, 'both': 0}
    nterms = 0
    for item in wl:
        w = tuple(item['word'])
        terms = item['terms']
        S = [[ZERO] * 3 for _ in range(3)]
        okc = True
        oku = True
        okcu = True
        for vv, cstr in terms:
            c = Fr(cstr)
            if not c > 0:
                okc = False
            v = [(Fr(p), Fr(q)) for p, q in vv]
            if all(iszero(x) for x in v):
                okc = False
            ru = [cb[k][w[k]] for k in range(6)]
            if not any(iszero(herm_ip(a, v)) for a in ru):
                oku = False
            if not any(iszero(herm_ip(vconj(a), v)) for a in ru):
                okcu = False
            for i in range(3):
                for j in range(3):
                    t = mul(v[i], cj(v[j]))
                    S[i][j] = add(S[i][j], (c * t[0], c * t[1]))
            nterms += 1
        isI = all(S[i][j] == (ONE if i == j else ZERO) for i in range(3) for j in range(3))
        if not (okc and isI and (oku or okcu)):
            nfail += 1
            if nfail <= 5:
                log('  FAIL word', w, 'c>0&v!=0', okc, 'sum==I', isI, 'orth u', oku, 'orth conj', okcu)
        if oku and okcu:
            conv_count['both'] += 1
        elif oku:
            conv_count['u'] += 1
        elif okcu:
            conv_count['conj_u'] += 1
    log('part (b): words failing:', nfail, '; terms checked:', nterms,
        '; orthogonality convention per word (u only / conj only / both):', conv_count)
    res['b_fail'] = nfail
    res['b_terms'] = nterms
    res['b_convention_counts'] = conv_count
    part_b = cover and nfail == 0
    res['part_b_pass'] = part_b
    log('PART (b) PASS:', part_b)
    res['claim_W_equals_I3_exact'] = bool(part_a and part_b and match_sets)
    res['seconds'] = time.time() - T0
    log('CLAIM W = {I/3} certified exactly:', res['claim_W_equals_I3_exact'], '(%.1fs)' % res['seconds'])
    return res


if __name__ == '__main__':
    cert_dir = sys.argv[1] if len(sys.argv) > 1 else \
        '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
    out = sys.argv[2] if len(sys.argv) > 2 else 'check_W_exact.json'
    r = main(cert_dir)
    r['log'] = LOG
    json.dump(r, open(out, 'w'), indent=1, default=str)
