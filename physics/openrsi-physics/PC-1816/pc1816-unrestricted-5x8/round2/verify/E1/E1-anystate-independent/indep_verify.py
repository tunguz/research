#!/usr/bin/env python3
"""Independent exact re-check of claim E1-anystate (written from scratch; reads
only the JSON inputs of the track, none of its code).

Model: Alice rays a (18 of them, 6 orthonormal bases).  A word w = one ray per
basis.  A set T of words is excludable by ONE Bob setting at marginal G iff
G in C(T) = cone{v v^+ : v hits every word of T}, where v hits w iff a^+ v = 0
for some ray a of w.  The hitting vectors form finitely many "special" lines
(perpendicular to >= 2 non-parallel rays) plus the planes a-perp for rays a
common to all words of T.  A certificate H for T at G = I: Tr H < 0,
v^+ H v >= 0 on every special line hitting T, H PSD on a-perp for every ray a
common to T.

Arithmetic: Z[s], s = sqrt(-3), elements (p, q) = p + q s; exact integers and
Fractions only.  Standard library only.

Convention: CONV = 'plain' uses rays a = u (the listed outcome vectors),
'conj' uses a = conj(u) (steered convention).  The claims are invariant under
global complex conjugation (conj(state), conj(POVMs), conj(bases) gives the
same probabilities), so passing in either convention proves the claim for the
configuration; both are tried and reported.
"""
import itertools
import json
import sys
import time
from fractions import Fraction

# ---------------------------------------------------------------- Z[s] ------
def zmul(x, y):
    return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def zadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def zsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def zconj(x):
    return (x[0], -x[1])


def znorm(x):
    return x[0] * x[0] + 3 * x[1] * x[1]


def herm_inner(a, b):
    """a^+ b"""
    r = (0, 0)
    for ai, bi in zip(a, b):
        r = zadd(r, zmul(zconj(ai), bi))
    return r


def cross(a, b):
    return (zsub(zmul(a[1], b[2]), zmul(a[2], b[1])),
            zsub(zmul(a[2], b[0]), zmul(a[0], b[2])),
            zsub(zmul(a[0], b[1]), zmul(a[1], b[0])))


def is_zero_vec(v):
    return all(c == (0, 0) for c in v)


def parallel(a, b):
    return is_zero_vec(cross(a, b))


def proj_key(v):
    """canonical projective key with Fractions: divide by first nonzero entry"""
    k = next(i for i in range(3) if v[i] != (0, 0))
    d = v[k]
    n = znorm(d)
    dc = zconj(d)
    out = []
    for c in v:
        p = zmul(c, dc)
        out.append((Fraction(p[0], n), Fraction(p[1], n)))
    return tuple(out)


# 2 * zeta^k, zeta = exp(i pi / 3) = (1 + s)/2
Z6 = [(2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1)]


# ------------------------------------------------------- E57 library --------
def e57_library():
    """Own re-implementation of the E57 indexing convention: vectors with
    entries in {0} u units of Z[w] (w = exp(2 pi i/3)), enumerated by
    itertools.product over [0, 1, -w^2, w, -1, w^2, -w], canonical ray = unit
    multiple with first nonzero entry equal to 1 + w (= zeta), first-appearance
    order; bases = mutually orthogonal triples i<j<k in lexicographic order."""
    # unit list in zeta exponents: 1=z^0, -w^2=1+w=z^1, w=z^2, -1=z^3, w^2=z^4, -w=z^5
    vals = [None, 0, 1, 2, 3, 4, 5]   # None = zero entry, else zeta exponent
    rays = []
    seen = set()
    for v in itertools.product(vals, repeat=3):
        if all(c is None for c in v):
            continue
        k = next(i for i in range(3) if v[i] is not None)
        sh = (1 - v[k]) % 6           # multiply by zeta^sh so first nonzero = zeta^1
        c = tuple(None if e is None else (e + sh) % 6 for e in v)
        if c not in seen:
            seen.add(c)
            rays.append(c)
    def vec(c):
        return tuple((0, 0) if e is None else Z6[e] for e in c)
    R = [vec(c) for c in rays]
    bases = []
    n = len(R)
    O = [[herm_inner(R[i], R[j]) == (0, 0) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if not O[i][j]:
                continue
            for k in range(j + 1, n):
                if O[i][k] and O[j][k]:
                    bases.append((i, j, k))
    return rays, R, bases


# ------------------------------------------------------------ setup ---------
class Config:
    def __init__(self, bases_exp, conv):
        self.conv = conv
        rays = []
        for B in bases_exp:
            for e in B:
                u = tuple(Z6[k % 6] for k in e)
                a = tuple(zconj(c) for c in u) if conv == 'conj' else u
                rays.append(a)
        self.rays = rays                # index 3*x + o
        self.nb = len(bases_exp)
        # checks: orthonormal bases, no parallel rays
        for x in range(self.nb):
            for o1 in range(3):
                a = rays[3 * x + o1]
                assert herm_inner(a, a) == (12, 0)
                for o2 in range(o1 + 1, 3):
                    assert herm_inner(a, rays[3 * x + o2]) == (0, 0), 'basis not orthogonal'
        for i in range(18):
            for j in range(i + 1, 18):
                assert not parallel(rays[i], rays[j]), 'parallel rays'
        self.cross_orth = [(i, j) for i in range(18) for j in range(i + 1, 18)
                           if i // 3 != j // 3 and herm_inner(rays[i], rays[j]) == (0, 0)]
        # special lines
        lines = {}
        for i in range(18):
            for j in range(i + 1, 18):
                v = tuple(zconj(c) for c in cross(rays[i], rays[j]))
                assert herm_inner(rays[i], v) == (0, 0) and herm_inner(rays[j], v) == (0, 0)
                key = proj_key(v)
                if key not in lines:
                    lines[key] = v
        self.lines = list(lines.values())
        self.inc = []
        for v in self.lines:
            m = 0
            for i in range(18):
                if herm_inner(rays[i], v) == (0, 0):
                    m |= 1 << i
            self.inc.append(m)
        # line classification
        stats = {}
        for v, m in zip(self.lines, self.inc):
            nbits = bin(m).count('1')
            setts = len({i // 3 for i in range(18) if m >> i & 1})
            is_ray = any(parallel(v, r) for r in rays)
            key = 'inc%d_sett%d_%s' % (nbits, setts, 'aliceray' if is_ray else 'other')
            stats[key] = stats.get(key, 0) + 1
        self.line_stats = stats

    def word_mask(self, w):
        return sum(1 << (3 * x + o) for x, o in enumerate(w))

    def needs(self, T):
        """bitmask of required lines and of required planes for word set T"""
        wm = [self.word_mask(w) for w in T]
        L = 0
        for li, m in enumerate(self.inc):
            if all(m & q for q in wm):
                L |= 1 << li
        common = wm[0]
        for q in wm[1:]:
            common &= q
        return L, common


def Hmat(h):
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = h
    return [[(h00, 0), (x01, y01), (x02, y02)],
            [(x01, -y01), (h11, 0), (x12, y12)],
            [(x02, -y02), (x12, -y12), (h22, 0)]]


def form(H, a, b):
    """a^+ H b"""
    r = (0, 0)
    for i in range(3):
        if a[i] == (0, 0):
            continue
        ca = zconj(a[i])
        t = (0, 0)
        for j in range(3):
            if b[j] != (0, 0):
                t = zadd(t, zmul(H[i][j], b[j]))
        r = zadd(r, zmul(ca, t))
    return r


def plane_psd(H, cfg, ray_index):
    x, o = divmod(ray_index, 3)
    others = [cfg.rays[3 * x + oo] for oo in range(3) if oo != o]
    b, c = others
    m11 = form(H, b, b)
    m22 = form(H, c, c)
    m12 = form(H, b, c)
    assert m11[1] == 0 and m22[1] == 0
    if m11[0] < 0 or m22[0] < 0:
        return False
    return m11[0] * m22[0] - znorm(m12) >= 0


def good_masks(h, cfg):
    H = Hmat(h)
    tr = h[0] + h[1] + h[2]
    L = 0
    for li, v in enumerate(cfg.lines):
        q = form(H, v, v)
        assert q[1] == 0
        if q[0] >= 0:
            L |= 1 << li
    P = 0
    for i in range(18):
        if plane_psd(H, cfg, i):
            P |= 1 << i
    return tr, L, P


# ------------------------------------------------------------ parts ---------
def part_W(cert, cfg, log):
    tight = cert['tight']
    ok = True
    Hs = []
    cs = []
    for t in tight:
        w = t['word']
        h = t['H']
        H = Hmat(h)
        if h[0] + h[1] + h[2] != 0:
            ok = False
            log('W: not traceless %s' % w)
        for x, o in enumerate(w):
            if not plane_psd(H, cfg, 3 * x + o):
                ok = False
                log('W: not PSD on plane of ray (%d,%d) for word %s' % (x, o, w))
        c = Fraction(t['c'])
        if c <= 0:
            ok = False
        Hs.append([Fraction(v) for v in h])
        cs.append(c)
    # distinct words, each a valid word
    words = [tuple(t['word']) for t in tight]
    if len(set(words)) != len(words) or any(len(w) != 6 or any(o not in (0, 1, 2) for o in w) for w in words):
        ok = False
        log('W: bad word list')
    S = [sum(c * H[k] for c, H in zip(cs, Hs)) for k in range(9)]
    if any(v != 0 for v in S):
        ok = False
        log('W: weighted sum not zero: %s' % S)
    # exact rank
    M = [row[:] for row in Hs]
    rank = 0
    ncol = 9
    r = 0
    for col in range(ncol):
        piv = next((i for i in range(r, len(M)) if M[i][col] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        for i in range(len(M)):
            if i != r and M[i][col] != 0:
                f = M[i][col] / M[r][col]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    rank = r
    if rank != 8:
        ok = False
        log('W: rank %d != 8' % rank)
    log('W: %d tight duals, traceless+plane-PSD+sum-zero checks %s, rank %d' % (len(tight), 'OK' if ok else 'FAIL', rank))
    return ok, rank


def part_member(cert, cfg, log):
    ok = True
    words = [tuple(e['word']) for e in cert['words']]
    if sorted(words) != sorted(itertools.product(range(3), repeat=6)):
        ok = False
        log('member: word list is not all 729 words')
    maxterms = 0
    for e in cert['words']:
        w = e['word']
        S = [[(Fraction(0), Fraction(0)) for _ in range(3)] for _ in range(3)]
        maxterms = max(maxterms, len(e['terms']))
        for vec, cstr in e['terms']:
            v = tuple((int(p), int(q)) for p, q in vec)
            if cfg.conv == 'conj':
                pass
            c = Fraction(cstr)
            if c <= 0 or is_zero_vec(v):
                ok = False
            if not any(herm_inner(cfg.rays[3 * x + o], v) == (0, 0) for x, o in enumerate(w)):
                ok = False
            for i in range(3):
                for j in range(3):
                    p = zmul(v[i], zconj(v[j]))
                    S[i][j] = (S[i][j][0] + c * p[0], S[i][j][1] + c * p[1])
        for i in range(3):
            for j in range(3):
                if S[i][j] != ((Fraction(1) if i == j else Fraction(0)), Fraction(0)):
                    ok = False
    log('member: %d words, all-words-excludable-at-I check %s (max terms %d)' % (len(words), 'OK' if ok else 'FAIL', maxterms))
    return ok


def find_cert(need, goods):
    L, P = need
    for idx, (tr, gl, gp) in enumerate(goods):
        if tr < 0 and (L & ~gl) == 0 and (P & ~gp) == 0:
            return idx
    return None


def part_P(cert, cfg, log, goods):
    words = [tuple(w) for w in cert['test_set']]
    wts = cert['weights']
    U = cert['U']
    n = len(words)
    ok = True
    if len(set(words)) != n or any(len(w) != 6 or any(o not in (0, 1, 2) for o in w) for w in words):
        ok = False
        log('P: bad test set')
    if any(not isinstance(x, int) or x < 0 for x in wts):
        ok = False
    total = sum(wts)
    # every pair among the n test words: is it refuted by some listed cert?
    t0 = time.time()
    refuted = set()
    for i in range(n):
        for j in range(i + 1, n):
            need = cfg.needs([words[i], words[j]])
            if find_cert(need, goods) is not None:
                refuted.add((i, j))
    listed = set(tuple(sorted(p)) for p in cert['incompatible_pairs'])
    log('P: pairs refuted by some listed certificate: %d of %d (%.1fs); listed incompatible pairs %d; listed-but-not-refuted %d; refuted-but-not-listed %d'
        % (len(refuted), n * (n - 1) // 2, time.time() - t0, len(listed), len(listed - refuted), len(refuted - listed)))
    # compatibility graph = pairs NOT refuted (conservative: uses my own refutations only)
    adj = [0] * n
    for i in range(n):
        for j in range(i + 1, n):
            if (i, j) not in refuted:
                adj[i] |= 1 << j
                adj[j] |= 1 << i
    # enumerate cliques in increasing vertex order; a clique of weight > U is
    # recorded and not extended (every superset contains it).  Every
    # inclusion-minimal heavy clique has a light parent, so all are found.
    CAP = 1000000
    light = []
    heavy = []
    aborted = [False]
    def ext(cl, w, cand):
        if len(light) + len(heavy) > CAP:
            aborted[0] = True
            return
        if w > U:
            heavy.append(cl)
            return
        light.append(w)
        while cand:
            v = cand & -cand
            vi = v.bit_length() - 1
            cand &= ~v
            ext(cl + [vi], w + wts[vi], cand & adj[vi])
    for v in range(n):
        later = adj[v] & ~((1 << (v + 1)) - 1)
        ext([v], wts[v], later)
    if aborted[0]:
        ok = False
        log('P: clique enumeration ABORTED at cap %d (graph too dense: certificates do not fit this convention)' % CAP)
        return ok, dict(aborted=True, refuted_pairs=len(refuted), listed_pairs=len(listed),
                        listed_not_refuted=len(listed - refuted))
    heavy_min = [cl for cl in heavy if all(sum(wts[i] for i in cl) - wts[i] <= U for i in cl)]
    sizes = {}
    for cl in heavy_min:
        sizes[len(cl)] = sizes.get(len(cl), 0) + 1
    maxlight = max(light) if light else 0
    log('P: %d light cliques (max weight %d), %d heavy leaves; inclusion-minimal cliques of weight > %d: %d, by size %s'
        % (len(light), maxlight, len(heavy), U, len(heavy_min), sizes))
    unref = []
    for cl in heavy_min:
        need = cfg.needs([words[i] for i in cl])
        if find_cert(need, goods) is None:
            unref.append(cl)
    if unref:
        ok = False
        log('P: UNREFUTED minimal heavy cliques: %d, e.g. %s' % (len(unref), unref[:5]))
    else:
        log('P: all minimal heavy cliques refuted by listed certificates')
    best = maxlight if not unref else max(sum(wts[i] for i in cl) for cl in unref)
    maxclique = None
    cliques = light
    log('P: max weight of a clique containing no refuted heavy subset >= %d (= max light clique weight if no unrefuted; U = %d); total weight %d; bound total/U = %s'
        % (best, U, total, Fraction(total, U)))
    if best > U:
        ok = False
    return ok, dict(total=total, U=U, n=n, refuted_pairs=len(refuted), listed_pairs=len(listed),
                    listed_not_refuted=len(listed - refuted), light_cliques=len(cliques), heavy_leaves=len(heavy),
                    minimal_heavy=len(heavy_min), minimal_heavy_sizes=sizes, unrefuted=len(unref),
                    max_unrefuted_clique_weight=best)


def main():
    root = sys.argv[1]
    out = {}
    logf = open(sys.argv[2], 'w') if len(sys.argv) > 2 else None
    def log(s):
        print(s, flush=True)
        if logf:
            logf.write(s + '\n')
            logf.flush()
    W = json.load(open(root + '/cert_W.json'))
    P = json.load(open(root + '/cert_P435.json'))
    Mm = json.load(open(root + '/cert_member.json'))
    # --- part 0: library identity
    rays, R, bases = e57_library()
    log('E57: %d rays, %d bases' % (len(rays), len(bases)))
    idx = [10, 11, 12, 14, 16, 19]
    lib_exp = []
    for b in idx:
        lib_exp.append([list(rays[r]) for r in bases[b]])
    for name, cert in (('W', W), ('P435', P), ('member', Mm)):
        same = cert['basis_library_indices'] == idx
        cb = cert['bases']
        eq_order = True
        eq_set = True
        for x in range(6):
            cu = [tuple(Z6[k % 6] for k in e) for e in cb[x]]
            lu = [R[r] for r in bases[idx[x]]]
            eq_order &= all(parallel(cu[o], lu[o]) for o in range(3))
            eq_set &= all(any(parallel(c, l) for l in lu) for c in cu)
        log('E57 identity %s: indices %s, bases equal as rays in order: %s, as sets: %s' % (name, same, eq_order, eq_set))
        out['identity_' + name] = dict(indices=same, eq_order=eq_order, eq_set=eq_set)
    assert W['bases'] == P['bases'] == Mm['bases']
    for conv in ('plain', 'conj'):
        log('=========== convention %s' % conv)
        cfg = Config(P['bases'], conv)
        log('lines: %d  classification %s ; cross-setting orthogonal ray pairs: %d' % (len(cfg.lines), cfg.line_stats, len(cfg.cross_orth)))
        res = dict(lines=len(cfg.lines), line_stats=cfg.line_stats)
        okW, rank = part_W(W, cfg, log)
        res['W_ok'] = okW
        res['W_rank'] = rank
        okM = part_member(Mm, cfg, log)
        res['member_ok'] = okM
        t0 = time.time()
        goods = [good_masks(h, cfg) for h in P['certs']]
        ntr = sum(1 for g in goods if g[0] < 0)
        log('P: %d certificates processed (%.1fs), %d with Tr H < 0' % (len(goods), time.time() - t0, ntr))
        okP, info = part_P(P, cfg, log, goods)
        res['P_ok'] = okP
        res['P_info'] = info
        out[conv] = res
    json.dump(out, open(sys.argv[3] if len(sys.argv) > 3 else 'indep_results.json', 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
