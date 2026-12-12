#!/usr/bin/env python3
"""Independent re-check of the second half of claim Z6: which Z6c classes are
equivalent to configurations that round one evaluated, and which are new.

A. For every class of the track's z6c_classes.json (read as data) and every
   round-one configuration it names, rebuild that configuration exactly over
   Q(omega) from the stored floats of attack/povm/families/data/cfg_*.json
   (all stored versions of the name), and test equivalence with my own exact
   rebuild of the Z6c class representative:
     - monomial claims: exact monomial(+conj) map search (qw_exact.find_monomial);
     - unitary claims: exact invariants + my own float unitary map search.
   Configurations that are not over Q(omega) (Gaussian) are tested by the float
   unitary/monomial search only.
B. Check that each named configuration has a record in each listed result file.
C. New classes: compare their exact invariants with every configuration with 7
   distinct bases stored in any round-one families cfg file, and test them
   against the whole E57 library (22 bases of the 57 rays with entries in
   {0} u sixth roots of unity): a class whose basis-pair overlap matrix does not
   occur between two E57 bases cannot be equivalent to any E57 configuration
   (this covers the 184 seven-basis E57 orbits of track C2 and every mubF6
   configuration).  Also list the Z6c configurations evaluated by round one's
   C3 skeptic runs (verify/C3) and their classes.
Writes roundone_equiv.json.
"""
import cmath
import collections
import glob
import itertools
import json
import math
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import qw_exact as Q  # noqa: E402

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
FAM = os.path.join(ROOT, 'attack', 'povm', 'families')
TRACK = os.path.join(ROOT, 'round2', 'phasecopy', 'data', 'z6c_classes.json')


def log(*a):
    print(*a, flush=True)


def float_cfg(spec):
    return [[np.array([complex(*z) for z in v]) for v in B] for B in spec]


def exact_from_float(al):
    out = []
    for B in al:
        XB = []
        for v in B:
            P, dev = Q.exact_proj_from_float(list(v), nmax=400)
            if P is None or dev > 1e-9:
                return None
            XB.append(P)
        out.append(XB)
    return Q.distinct(out)


def exact_to_float_rays(al):
    """Return float unit vectors for exact projectors (column of max diagonal)."""
    res = []
    for B in al:
        R = []
        for P in B:
            M = np.array([[Q.qc(P[i][j]) for j in range(3)] for i in range(3)])
            k = int(np.argmax(np.real(np.diag(M))))
            v = M[:, k] / math.sqrt(np.real(M[k, k]))
            R.append(v)
        res.append(R)
    return res


# ------------------------------------------------------------ float unitary search
def fproj(v):
    v = v / np.linalg.norm(v)
    return np.outer(v, v.conj())


def fdistinct(al, tol=1e-8):
    out = []
    for B in al:
        Ps = [fproj(v) for v in B]
        dup = False
        for C in out:
            if all(min(np.abs(P - Qm).max() for Qm in C) < tol for P in Ps):
                dup = True
                break
        if not dup:
            out.append(Ps)
    return out


def fmatch(A, B, tol=1e-7):
    if len(A) != len(B):
        return False
    used = set()
    for X in A:
        hit = None
        for j, Y in enumerate(B):
            if j in used:
                continue
            if all(min(np.abs(P - Qm).max() for Qm in Y) < tol for P in X):
                hit = j
                break
        if hit is None:
            return False
        used.add(hit)
    return True


def f_find_unitary(A, B, tol=1e-7, monomial_only=False):
    """A, B: lists of bases of float projectors.  Search U (unitary, or unitary
    times complex conjugation) mapping the set A onto the set B.  U is fixed by
    the image of A's first basis (a basis of B, ordered) up to a diagonal phase,
    which is forced by an anchor ray.  If monomial_only, A[0] and B's image basis
    must be the standard basis."""
    if len(A) != len(B):
        return None
    E = np.eye(3)
    # basis vectors of A[0]
    def vecs(Ps):
        out = []
        for P in Ps:
            k = int(np.argmax(np.real(np.diag(P))))
            out.append(P[:, k] / math.sqrt(np.real(P[k, k])))
        return out
    VA = np.array(vecs(A[0])).T            # columns
    targets = range(len(B))
    for c in (0, 1):
        A1 = [[(P.conj() if c else P) for P in X] for X in A]
        VA1 = VA.conj() if c else VA
        for j in targets:
            VB = np.array(vecs(B[j])).T
            for perm in itertools.permutations(range(3)):
                Pm = VB[:, list(perm)]
                # U0 = Pm VA1^dag maps A1[0] onto B[j]; remaining freedom U = Pm D VA1^dag
                A2 = [[VA1.conj().T @ P @ VA1 for P in X] for X in A1]   # A1 in its own first basis
                B2 = [[Pm.conj().T @ Qm @ Pm for Qm in Y] for Y in B]    # B in basis Pm
                if monomial_only and not (np.allclose(np.abs(VA1), E, atol=1e-9) and np.allclose(np.abs(Pm), np.abs(Pm) * 0 + np.eye(3)[:, list(perm)], atol=1e-9)):
                    continue
                raysA = [P for X in A2 for P in X]
                raysB = [Qm for Y in B2 for Qm in Y]
                # anchor: ray of A2 with largest min(|P01|,|P02|), else partial
                anc = max(raysA, key=lambda P: min(abs(P[0, 1]), abs(P[0, 2])))
                cands = []
                if min(abs(anc[0, 1]), abs(anc[0, 2])) > 1e-6:
                    for Qm in raysB:
                        if np.abs(np.diag(Qm) - np.diag(anc)).max() > 1e-7:
                            continue
                        if min(abs(Qm[0, 1]), abs(Qm[0, 2])) < 1e-6:
                            continue
                        u1 = Qm[0, 1] / anc[0, 1]
                        u2 = Qm[0, 2] / anc[0, 2]
                        if abs(abs(u1) - 1) < 1e-6 and abs(abs(u2) - 1) < 1e-6:
                            cands.append((u1, u2))
                else:
                    # partial supports: brute-force phases from separate anchors
                    def edge(i, jj):
                        rs = [P for P in raysA if abs(P[i, jj]) > 1e-6]
                        if not rs:
                            return [None]
                        R = rs[0]
                        out = []
                        for Qm in raysB:
                            if np.abs(np.diag(Qm) - np.diag(R)).max() > 1e-7 or abs(Qm[i, jj]) < 1e-6:
                                continue
                            out.append(Qm[i, jj] / R[i, jj])
                        return out
                    U1 = edge(0, 1)
                    U2 = edge(0, 2)
                    U12 = edge(1, 2)
                    for a in U1:
                        for b in U2:
                            if a is None and b is None:
                                for t in U12:
                                    cands.append((1.0, t if t is not None else 1.0))
                            elif a is None:
                                for t in U12:
                                    # conj(u1) u2 = t -> u1 = conj(t / u2)... u1 = u2 / t with |t| = 1
                                    cands.append(((b / t) if t is not None else 1.0, b))
                            elif b is None:
                                for t in U12:
                                    cands.append((a, (a * t) if t is not None else 1.0))
                            else:
                                cands.append((a, b))
                for u1, u2 in cands:
                    D = np.diag([1.0, np.conj(u1), np.conj(u2)])
                    A3 = [[D @ P @ D.conj().T for P in X] for X in A2]
                    if fmatch(A3, B2, tol):
                        return {'conj': c, 'target_basis': j, 'perm': list(perm)}
    return None


# ------------------------------------------------------------ E57 library
def e57_bases():
    z = [cmath.exp(1j * math.pi * k / 3) for k in range(6)]
    rays = []
    def add(v):
        v = np.array(v, dtype=complex)
        v = v / np.linalg.norm(v)
        for w in rays:
            if abs(abs(np.vdot(w, v)) - 1) < 1e-9:
                return
        rays.append(v)
    for k in range(3):
        e = [0, 0, 0]
        e[k] = 1
        add(e)
    for i, j in itertools.combinations(range(3), 2):
        for a in z:
            v = [0, 0, 0]
            v[i] = 1
            v[j] = a
            add(v)
    for a in z:
        for b in z:
            add([1, a, b])
    assert len(rays) == 57, len(rays)
    bases = []
    for t in itertools.combinations(range(57), 3):
        if all(abs(np.vdot(rays[p], rays[q])) < 1e-9 for p, q in itertools.combinations(t, 2)):
            bases.append([rays[i] for i in t])
    return rays, bases


def main():
    t0 = time.time()
    track = json.load(open(TRACK))
    mine = json.load(open(os.path.join(HERE, 'classes_exact.json')))
    # exact rebuild of my class reps (reuse the exact construction)
    import z6_classes_exact as ZE   # noqa: F401  (only for constants)
    seeds = json.load(open(os.path.join(FAM, 'data', 'seeds_eis21.json')))
    seedP = []
    for s in seeds:
        M = [[complex(*zz) for zz in row] for row in s['matrix']]
        seedP.append([Q.exact_proj_from_float([M[i][j] for i in range(3)])[0] for j in range(3)])
    STD = [Q.std_proj(k) for k in range(3)]

    def build(nm):
        sname, var = nm.split(':')
        si = int(sname.split('_')[1])
        gen = var.split('_')[1]
        a, b = int(gen[0]), int(gen[1])
        H = sorted({((t * a) % 6, (t * b) % 6) for t in range(6)})
        al = [list(STD)]
        for e1, e2 in H:
            d = (Q.ONE, Q.qpow(Q.ZETA, e1), Q.qpow(Q.ZETA, e2))
            al.append([Q.conj_diag(P, d) for P in seedP[si]])
        return Q.distinct(al)

    # all round-one families configurations, all stored versions
    versions = collections.defaultdict(list)
    for f in sorted(glob.glob(os.path.join(FAM, 'data', 'cfg_*.json'))):
        for c in json.load(open(f)):
            if c['alice'] not in [v[1] for v in versions[c['name']]]:
                versions[c['name']].append((os.path.basename(f), c['alice']))
    log('round-one families configurations:', len(versions), '; names with >1 distinct stored version:',
        sum(1 for v in versions.values() if len(v) > 1))

    def has_record(name, fname):
        p = os.path.join(FAM, 'data', fname)
        if fname.endswith('.jsonl'):
            for line in open(p):
                try:
                    r = json.loads(line)
                except Exception:
                    continue
                if r.get('name') == name:
                    return True
            return False
        r = json.load(open(p))
        if isinstance(r, dict):
            return r.get('name') == name
        if isinstance(r, list):
            return any(isinstance(x, dict) and x.get('name') == name for x in r)
        return False

    # ---------------- A + B: claimed equivalences
    resA = []
    n_old_ok = 0
    n_old_cfgs = 0
    for c in track:
        claims = [('monomial', e) for e in c['evaluated_monomial_equiv']] + \
                 [('unitary', e) for e in c['evaluated_unitary_equiv']]
        if not claims:
            continue
        rep = build(c['rep'])
        rep_inv = Q.invariants(rep)
        rec = {'class': c['class'], 'rep': c['rep'], 'm': len(rep), 'n_members': c['n_members'], 'checks': []}
        any_ok = False
        for kind, e in claims:
            nm = e['name']
            vs = versions.get(nm, [])
            ch = {'name': nm, 'kind': kind, 'n_versions': len(vs), 'versions': []}
            for fname, spec in vs:
                al = float_cfg(spec)
                ex = exact_from_float(al)
                vrec = {'file': fname}
                if ex is not None:
                    vrec['exact'] = True
                    vrec['m'] = len(ex)
                    mp = Q.find_monomial(rep, ex)
                    vrec['monomial_exact'] = mp is not None
                    vrec['invariants_equal'] = (Q.invariants(ex) == rep_inv)
                    if mp is None and vrec['invariants_equal']:
                        A = [[fproj(v) for v in B] for B in exact_to_float_rays(rep)]
                        Bf = fdistinct(al)
                        vrec['unitary_float'] = f_find_unitary(A, Bf) is not None
                else:
                    vrec['exact'] = False
                    A = [[fproj(v) for v in B] for B in exact_to_float_rays(rep)]
                    Bf = fdistinct(al)
                    vrec['m'] = len(Bf)
                    vrec['unitary_float'] = f_find_unitary(A, Bf) is not None
                    # monomial in float: both contain the std basis
                    vrec['monomial_float'] = vrec['unitary_float'] and _float_monomial(A, Bf)
                ch['versions'].append(vrec)
            ch['records'] = {fn: has_record(nm, fn) for fn in e['files']}
            ok_equiv = bool(vs) and all(
                (v.get('monomial_exact') or v.get('monomial_float')) if kind == 'monomial'
                else (v.get('monomial_exact') or v.get('unitary_float') or v.get('monomial_float'))
                for v in ch['versions'])
            ch['equivalence_confirmed'] = ok_equiv
            ch['evaluated_confirmed'] = any(ch['records'].values())
            if ok_equiv and ch['evaluated_confirmed']:
                any_ok = True
            rec['checks'].append(ch)
        rec['confirmed_equiv_to_evaluated'] = any_ok
        if any_ok:
            n_old_ok += 1
            n_old_cfgs += c['n_members']
        resA.append(rec)
    log('old classes: %d listed, %d confirmed (equivalence + record), covering %d configurations; %.1fs'
        % (len(resA), n_old_ok, n_old_cfgs, time.time() - t0))
    bad = [(r['class'], ch['name'], ch['equivalence_confirmed'], ch['evaluated_confirmed'])
           for r in resA for ch in r['checks'] if not (ch['equivalence_confirmed'] and ch['evaluated_confirmed'])]
    log('individual claimed equivalences not confirmed:', bad)

    # ---------------- C: new classes
    new = [c for c in track if not c['evaluated_monomial_equiv'] and not c['evaluated_unitary_equiv']]
    new_reps = {c['rep']: build(c['rep']) for c in new}
    log('new classes', len(new), 'members', sum(c['n_members'] for c in new),
        'm values', collections.Counter(len(v) for v in new_reps.values()))
    new_inv = {nm: Q.invariants(al) for nm, al in new_reps.items()}
    # every round-one families cfg with m = 7 (exact if possible, else float overlap multiset)
    r1_m7 = []
    for nm, vs in versions.items():
        if ':Z6c_' in nm:
            continue
        for fname, spec in vs:
            if len(spec) < 7:
                continue
            al = float_cfg(spec)
            fd = fdistinct(al)
            if len(fd) != 7:
                continue
            ex = exact_from_float(al)
            r1_m7.append((nm, fname, ex, fd))
    log('round-one families configurations with 7 distinct bases:', len(r1_m7),
        '(exact over Q(omega): %d)' % sum(1 for x in r1_m7 if x[2] is not None))
    new_vs_r1 = []
    def fover(fd):
        rays = [P for X in fd for P in X]
        return tuple(sorted(round(float(np.real(np.trace(P @ Qm))), 6) for P, Qm in itertools.combinations(rays, 2)))
    def eover(al):
        rays = [P for X in al for P in X]
        return tuple(sorted(round(float(Q.overlap(P, Qm)), 6) for P, Qm in itertools.combinations(rays, 2)))
    new_over = {nm: eover(al) for nm, al in new_reps.items()}
    for nm, fname, ex, fd in r1_m7:
        if ex is not None:
            inv = Q.invariants(ex)
            hits = [n for n, v in new_inv.items() if v == inv]
        else:
            ov = fover(fd)
            hits = [n for n, v in new_over.items() if v == ov]
        if hits:
            new_vs_r1.append({'roundone': nm, 'file': fname, 'new_class_reps_with_equal_invariants': hits})
    log('round-one m=7 families configurations sharing invariants with a new class:', len(new_vs_r1))

    # E57 library test
    rays57, bases57 = e57_bases()
    log('E57: %d rays, %d bases' % (len(rays57), len(bases57)))
    def canon_pair_f(X, Y):
        M = [[round(abs(np.vdot(a, b)) ** 2, 6) for b in Y] for a in X]
        best = None
        for Mx in (M, [list(r) for r in zip(*M)]):
            for p in itertools.permutations(range(3)):
                for q in itertools.permutations(range(3)):
                    t = tuple(Mx[p[i]][q[j]] for i in range(3) for j in range(3))
                    if best is None or t < best:
                        best = t
        return best
    e57_pairs = set(canon_pair_f(X, Y) for X, Y in itertools.combinations(bases57, 2))
    e57_over = set(round(abs(np.vdot(a, b)) ** 2, 6) for a, b in itertools.combinations(rays57, 2))
    e57_res = {}
    for nm, al in new_reps.items():
        fr = exact_to_float_rays(al)
        pairs = set(canon_pair_f(X, Y) for X, Y in itertools.combinations(fr, 2))
        over = set(round(abs(np.vdot(a, b)) ** 2, 6) for X in fr for Y in fr if X is not Y for a in X for b in Y)
        e57_res[nm] = {'pairs_not_in_E57': len(pairs - e57_pairs), 'overlaps_not_in_E57': sorted(over - e57_over)[:5]}
    n_excl = sum(1 for v in e57_res.values() if v['pairs_not_in_E57'] > 0)
    log('new classes excluded from every E57 configuration by a basis-pair overlap matrix: %d / %d'
        % (n_excl, len(e57_res)))

    # Z6c configurations evaluated by round-one skeptic runs
    skeptic = set()
    for f in glob.glob(os.path.join(ROOT, 'attack', 'verify', 'C3', '*', '*.jsonl')) + \
            glob.glob(os.path.join(ROOT, 'attack', 'verify', 'C3', '*', 'data', '*.jsonl')):
        for line in open(f):
            try:
                r = json.loads(line)
            except Exception:
                continue
            n = r.get('name') if isinstance(r, dict) else None
            if n and ':Z6c_' in n:
                skeptic.add((n, os.path.relpath(f, ROOT)))
    cls_of = {mem: c['class'] for c in track for mem in c['members']}
    newset = {c['class'] for c in new}
    sk = sorted({(n, cls_of.get(n), cls_of.get(n) in newset) for n, _ in skeptic})
    log('Z6c configurations with records in round-one verify/C3 runs:', len(sk),
        '; in new classes:', sum(1 for x in sk if x[2]),
        '; distinct new classes touched:', len({x[1] for x in sk if x[2]}))

    out = {'old_classes_listed': len(resA), 'old_classes_confirmed': n_old_ok,
           'old_configs_confirmed': n_old_cfgs, 'unconfirmed_claims': bad,
           'new_classes': len(new), 'new_configs': sum(c['n_members'] for c in new),
           'new_m_values': dict(collections.Counter(len(v) for v in new_reps.values())),
           'roundone_m7_families_configs': len(r1_m7),
           'roundone_m7_sharing_invariants_with_new': new_vs_r1,
           'e57_bases': len(bases57), 'new_classes_excluded_from_E57': n_excl, 'e57_detail': e57_res,
           'skeptic_z6c_records': [list(x) for x in sk],
           'old_detail': resA, 'time_s': time.time() - t0}
    json.dump(out, open(os.path.join(HERE, 'roundone_equiv.json'), 'w'), indent=1, default=str)
    log('wrote roundone_equiv.json; %.1fs' % (time.time() - t0))


def _float_monomial(A, B):
    """Float monomial test: unitary search restricted to std -> std (A[0], B's std)."""
    E = [fproj(np.eye(3)[k]) for k in range(3)]
    ia = [i for i, X in enumerate(A) if fmatch([X], [E])]
    ib = [i for i, X in enumerate(B) if fmatch([X], [E])]
    if not ia or not ib:
        return False
    A2 = [A[ia[0]]] + [X for i, X in enumerate(A) if i != ia[0]]
    B2 = [B[ib[0]]] + [X for i, X in enumerate(B) if i != ib[0]]
    r = _restricted(A2, B2)
    return r


def _restricted(A, B):
    # same as f_find_unitary but the first basis of A must go to the std basis of B (B[0])
    for c in (0, 1):
        A1 = [[(P.conj() if c else P) for P in X] for X in A]
        for perm in itertools.permutations(range(3)):
            Pm = np.eye(3)[:, list(perm)]
            B2 = [[Pm.T @ Qm @ Pm for Qm in Y] for Y in B]
            raysA = [P for X in A1 for P in X]
            raysB = [Qm for Y in B2 for Qm in Y]
            for u in _cands(raysA, raysB):
                D = np.diag([1.0, np.conj(u[0]), np.conj(u[1])])
                A3 = [[D @ P @ D.conj().T for P in X] for X in A1]
                if fmatch(A3, B2):
                    return True
    return False


def _cands(raysA, raysB):
    out = []
    def edge(i, j):
        rs = [P for P in raysA if abs(P[i, j]) > 1e-6]
        if not rs:
            return [None]
        R = rs[0]
        return [Qm[i, j] / R[i, j] for Qm in raysB
                if np.abs(np.diag(Qm) - np.diag(R)).max() < 1e-7 and abs(Qm[i, j]) > 1e-6]
    U1, U2, U12 = edge(0, 1), edge(0, 2), edge(1, 2)
    for a in U1:
        for b in U2:
            if a is None and b is None:
                for t in U12:
                    out.append((1.0, t if t is not None else 1.0))
            elif a is None:
                for t in U12:
                    out.append(((b / t) if t is not None else 1.0, b))
            elif b is None:
                for t in U12:
                    out.append((a, (a * t) if t is not None else 1.0))
            else:
                out.append((a, b))
    return out


if __name__ == '__main__':
    main()
