#!/usr/bin/env python3
"""Independent exact re-check (Python standard library only) of claim F2-2:

  552 single-word cuts (word w, integer Hermitian H over Z[w]) are valid on W,
  i.e. Tr(H G) >= 0 for every G in sum_{a in w} PSD(a^perp); and the orbit of
  H = [[-1, zeta, 0], [conj zeta, 0, 0], [0, 0, 1]] (word (0,1,1,1,1,1,1))
  gives G33 - G11 >= |G12| and G33 - G22 >= |G12| on W.

Written from scratch; it does not import any of the track's code.  Arithmetic
is in Q(sqrt(-3)) with elements stored as (p, q) = p + q*s, s = sqrt(-3),
s^2 = -3, p, q Fractions (the track uses a + b*w instead).

Validity of a cut on a plane a^perp is tested by TWO exact methods:
  (A) M = P H P with P = (a^+ a) I - a a^+ (range a^perp); H is PSD on a^perp
      iff the 3x3 Hermitian M is PSD iff all 7 principal minors of M are >= 0;
  (B) Gram-Schmidt basis (u1, u2) of a^perp built here; 2x2 compression
      C = [u_i^+ H u_j]; PSD iff C11 >= 0, C22 >= 0, det C >= 0.
The configuration (standard basis + diag(1,1,zeta^b) F, b = 0..5, zeta =
exp(i pi/3), F_jk = w^(jk)/sqrt3, w = zeta^2) is rebuilt from its definition,
in both the raw (u) and steered (conj u) conventions, and the certificate's ray
table is matched against it as a set of bases.

Usage: python3 verify_cuts_indep.py CUTS.json RAYTABLE.json OUT.json
"""
import itertools
import json
import sys
from fractions import Fraction as Fr

# ------------------------------------------------------------- Q(sqrt(-3))
Z0 = (Fr(0), Fr(0))
Z1 = (Fr(1), Fr(0))


def qa(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qs(x, y):
    return (x[0] - y[0], x[1] - y[1])


def qm(x, y):
    return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qc(x):
    return (x[0], -x[1])


def qn(x):                      # |x|^2
    return x[0] * x[0] + 3 * x[1] * x[1]


def qneg(x):
    return (-x[0], -x[1])


def qscal(r, x):
    return (r * x[0], r * x[1])


OMEGA = (Fr(-1, 2), Fr(1, 2))   # exp(2 pi i/3) = -1/2 + (sqrt3/2) i = -1/2 + (1/2) sqrt(-3)
ZETA = (Fr(1, 2), Fr(1, 2))     # exp(i pi/3)  =  1/2 + (1/2) sqrt(-3)


def qpow(x, k):
    r = Z1
    for _ in range(k):
        r = qm(r, x)
    return r


def from_aw(pair):
    """track encoding (a, b) = a + b*w  ->  (a - b/2) + (b/2) sqrt(-3)"""
    a, b = int(pair[0]), int(pair[1])
    return (Fr(a) - Fr(b, 2), Fr(b, 2))


def is_real(x):
    return x[1] == 0


# ------------------------------------------------------------- vectors / matrices
def vdot(u, v):                 # u^+ v
    s = Z0
    for x, y in zip(u, v):
        s = qa(s, qm(qc(x), y))
    return s


def vconj(u):
    return tuple(qc(x) for x in u)


def vsub(u, v):
    return tuple(qs(x, y) for x, y in zip(u, v))


def vscal(c, u):
    return tuple(qm(c, x) for x in u)


def line_key(v):
    """canonical representative of the complex line through v"""
    k = next(i for i, x in enumerate(v) if x != Z0)
    inv = qscal(1 / qn(v[k]), qc(v[k]))        # 1 / v[k]
    return tuple(qm(x, inv) for x in v)


def mmul(A, B):
    return [[(lambda i, j: _dot_row_col(A, B, i, j))(i, j) for j in range(3)] for i in range(3)]


def _dot_row_col(A, B, i, j):
    s = Z0
    for k in range(3):
        s = qa(s, qm(A[i][k], B[k][j]))
    return s


def herm_check(H):
    for i in range(3):
        if not is_real(H[i][i]):
            return False
        for j in range(3):
            if H[j][i] != qc(H[i][j]):
                return False
    return True


def det3(M):
    t1 = qm(M[0][0], qs(qm(M[1][1], M[2][2]), qm(M[1][2], M[2][1])))
    t2 = qm(M[0][1], qs(qm(M[1][0], M[2][2]), qm(M[1][2], M[2][0])))
    t3 = qm(M[0][2], qs(qm(M[1][0], M[2][1]), qm(M[1][1], M[2][0])))
    return qa(qs(t1, t2), t3)


def principal_minors_ok(M):
    """M Hermitian 3x3: PSD iff all principal minors >= 0. Returns (ok, min_minor)"""
    mins = []
    for i in range(3):
        assert is_real(M[i][i])
        mins.append(M[i][i][0])
    for i, j in itertools.combinations(range(3), 2):
        d = qs(qm(M[i][i], M[j][j]), qm(M[i][j], M[j][i]))
        assert is_real(d)
        mins.append(d[0])
    d = det3(M)
    assert is_real(d)
    mins.append(d[0])
    return all(m >= 0 for m in mins), mins


def proj_matrix(a):
    """P = (a^+ a) I - a a^+"""
    na = vdot(a, a)
    return [[qs(na if i == j else Z0, qm(a[i], qc(a[j]))) for j in range(3)] for i in range(3)]


def conj_transpose(A):
    return [[qc(A[j][i]) for j in range(3)] for i in range(3)]


def plane_basis(a):
    """orthogonal (not normalised) basis u1, u2 of a^perp by Gram-Schmidt"""
    P = proj_matrix(a)
    cols = [tuple(P[i][k] for i in range(3)) for k in range(3)]
    u1 = next(c for c in cols if any(x != Z0 for x in c))
    for c in cols:
        u2 = vsub(vscal(vdot(u1, u1), c), vscal(vdot(u1, c), u1))
        if any(x != Z0 for x in u2):
            break
    assert vdot(a, u1) == Z0 and vdot(a, u2) == Z0 and vdot(u1, u2) == Z0
    return u1, u2


def qform(H, u, v):             # u^+ H v
    s = Z0
    for i in range(3):
        for j in range(3):
            if H[i][j] != Z0:
                s = qa(s, qm(qm(qc(u[i]), H[i][j]), v[j]))
    return s


def psd_on_plane_A(H, a):
    P = proj_matrix(a)
    M = mmul(mmul(P, H), P)     # P is Hermitian
    ok, mins = principal_minors_ok(M)
    return ok, mins


def psd_on_plane_B(H, a):
    u1, u2 = plane_basis(a)
    c11 = qform(H, u1, u1)
    c22 = qform(H, u2, u2)
    c12 = qform(H, u1, u2)
    assert is_real(c11) and is_real(c22)
    det = c11[0] * c22[0] - qn(c12)
    return (c11[0] >= 0 and c22[0] >= 0 and det >= 0), (c11[0], c22[0], det)


# ------------------------------------------------------------- configuration
def configuration(steered):
    E = [(Z1, Z0, Z0), (Z0, Z1, Z0), (Z0, Z0, Z1)]
    bases = [E]
    for b in range(6):
        B = []
        for k in range(3):
            # column k of sqrt3 * diag(1,1,zeta^b) F : (1, w^k, zeta^b w^(2k))
            u = (Z1, qpow(OMEGA, k), qm(qpow(ZETA, b), qpow(OMEGA, 2 * k)))
            B.append(vconj(u) if steered else u)
        bases.append(B)
    # sanity: each basis orthogonal; 21 distinct lines
    for B in bases:
        for x, y in itertools.combinations(B, 2):
            assert vdot(x, y) == Z0
    keys = [line_key(a) for B in bases for a in B]
    assert len(set(keys)) == 21
    return bases


def basis_keyset(B):
    return frozenset(line_key(a) for a in B)


def main():
    cuts_path, table_path, out_path = sys.argv[1], sys.argv[2], sys.argv[3]
    assert qpow(OMEGA, 3) == Z1 and qpow(ZETA, 6) == Z1 and qm(ZETA, ZETA) == OMEGA
    assert from_aw((0, 1)) == OMEGA and from_aw((1, 1)) == ZETA
    report = {}

    raw = configuration(False)
    st = configuration(True)
    raw_set = {basis_keyset(B) for B in raw}
    st_set = {basis_keyset(B) for B in st}
    report['raw_equals_steered_as_set_of_bases'] = raw_set == st_set

    table = json.load(open(table_path))['ray_table']
    tab = [[tuple(from_aw(z) for z in a) for a in B] for B in table]
    assert len(tab) == 7 and all(len(B) == 3 for B in tab)
    tab_set = [basis_keyset(B) for B in tab]
    report['ray_table_bases_match_configuration'] = (set(tab_set) == raw_set and len(set(tab_set)) == 7)
    # orthogonality inside table bases
    for B in tab:
        for x, y in itertools.combinations(B, 2):
            assert vdot(x, y) == Z0
    # which configuration basis each table basis is (raw convention)
    raw_index = {basis_keyset(B): i for i, B in enumerate(raw)}
    report['table_basis_to_raw_basis_index'] = [raw_index.get(k) for k in tab_set]
    # cross-basis orthogonality (none expected): any orthogonal triple of lines is a basis
    rays = [a for B in tab for a in B]
    cross_orth = 0
    for i, j in itertools.combinations(range(21), 2):
        if i // 3 != j // 3 and vdot(rays[i], rays[j]) == Z0:
            cross_orth += 1
    report['orthogonal_pairs_across_bases'] = cross_orth

    data = json.load(open(cuts_path))
    cuts = data['cuts']
    report['n_cuts_in_file'] = len(cuts)
    seen = set()
    n_ok_A = n_ok_B = 0
    failures = []
    tight_planes = 0
    trace_values = []
    struct = []
    for idx, c in enumerate(cuts):
        w = tuple(int(x) for x in c['word'])
        assert len(w) == 7 and all(o in (0, 1, 2) for o in w)
        H = [[from_aw(c['H'][i][j]) for j in range(3)] for i in range(3)]
        # integrality in Z[w]: raw entries are integers by construction of from_aw
        assert herm_check(H), 'cut %d not Hermitian' % idx
        key = (w, tuple(tuple(tuple(map(int, c['H'][i][j])) for j in range(3)) for i in range(3)))
        seen.add(key)
        okA = okB = True
        for x, o in enumerate(w):
            a = tab[x][o]
            ok1, mins = psd_on_plane_A(H, a)
            ok2, (c11, c22, det) = psd_on_plane_B(H, a)
            if ok1 != ok2:
                failures.append({'cut': idx, 'basis': x, 'msg': 'methods disagree'})
            okA &= ok1
            okB &= ok2
            if ok2 and det == 0:
                tight_planes += 1
        if okA:
            n_ok_A += 1
        else:
            failures.append({'cut': idx, 'word': list(w), 'msg': 'not PSD on some plane (method A)'})
        if okB:
            n_ok_B += 1
        tr = H[0][0][0] + H[1][1][0] + H[2][2][0]
        trace_values.append(tr)
        # structured shape: diag (-1,0,1) or (0,-1,1), H13 = H23 = 0, |H12| = 1 sixth root
        d = (H[0][0][0], H[1][1][0], H[2][2][0])
        if d in ((-1, 0, 1), (0, -1, 1)) and H[0][2] == Z0 and H[1][2] == Z0:
            k = [m for m in range(6) if qpow(ZETA, m) == H[0][1]]
            struct.append({'cut': idx, 'word': list(w), 'diag': [int(t) for t in d],
                           'H12_zeta_power': k[0] if k else None})
    report['distinct_cuts'] = len(seen)
    report['cuts_psd_on_all_planes_method_A'] = n_ok_A
    report['cuts_psd_on_all_planes_method_B'] = n_ok_B
    report['failures'] = failures
    report['planes_where_cut_is_singular'] = tight_planes
    report['min_trace'] = str(min(trace_values))
    report['n_cuts_with_trace_zero'] = sum(1 for t in trace_values if t == 0)
    report['n_cuts_with_negative_trace'] = sum(1 for t in trace_values if t < 0)
    report['trace_zero_cut_indices'] = [i for i, t in enumerate(trace_values) if t == 0]
    report['structured_cuts'] = struct

    # ---- structured lemma: phases zeta^1, zeta^3 = -1, zeta^5 = conj(zeta) for both diagonal patterns
    need = {1, 3, 5}
    have = {}
    for s in struct:
        have.setdefault(tuple(s['diag']), set()).add(s['H12_zeta_power'])
    report['structured_phases_present'] = {str(k): sorted(v) for k, v in have.items()}
    report['structured_lemma_inputs_present'] = all(need <= have.get(dd, set()) for dd in ((-1, 0, 1), (0, -1, 1)))

    # the claim's displayed cut, independently constructed, on word (0,1,1,1,1,1,1) of the table
    Hc = [[(Fr(-1), Fr(0)), ZETA, Z0], [qc(ZETA), Z0, Z0], [Z0, Z0, Z1]]
    w0 = (0, 1, 1, 1, 1, 1, 1)
    okc = all(psd_on_plane_A(Hc, tab[x][o])[0] and psd_on_plane_B(Hc, tab[x][o])[0] for x, o in enumerate(w0))
    report['displayed_cut_psd_on_word_0111111'] = okc
    report['displayed_cut_in_file'] = any(s['word'] == list(w0) and s['diag'] == [-1, 0, 1] and s['H12_zeta_power'] == 1
                                          for s in struct)
    # rays of word (0,1,1,1,1,1,1) of the table, as normalised lines
    report['word_0111111_lines'] = [[[str(t) for t in z] for z in line_key(tab[x][o])] for x, o in enumerate(w0)]

    json.dump(report, open(out_path, 'w'), indent=1, default=str)
    print(json.dumps({k: v for k, v in report.items() if k not in ('structured_cuts', 'word_0111111_lines', 'trace_zero_cut_indices')},
                     default=str, indent=1))


if __name__ == '__main__':
    main()
