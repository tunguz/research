#!/usr/bin/env python3
"""C4 stress test (verifier), checks on the track's STORED evidence
(results/completion_e57_six.jsonl), for the 5 Cabello-type orbits:

 (a) consistency: max over projective masks m (conservative superset) of
     |m & S| for each stored survivor set S, versus the reported
     'largest_excludable' (a realizable projective mask is a POVM, so a
     larger realizable intersection with bb_complete=True would be a bug);
 (b) exact combinatorics: SAT (CaDiCaL) decides whether <= 6 conservative
     projective masks can hit every stored core (each core must contain a
     projectively covered word);
 (c) independent core validation: for every stored core T, an independent
     dual certificate H (own generator construction, own SDP via
     cvxpy/Clarabel) with tr H < 0, l^H l >= 0 on every eligible special
     line and U^H U >= 0 on every eligible plane a-perp; the certificate is
     re-verified in float64 after the shift H + eps I.
Imports the track's code read-only."""
import itertools, json, os, sys, time, warnings
warnings.filterwarnings('ignore')
import numpy as np
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results'); os.makedirs(OUT, exist_ok=True)


def own_generators(alice, tol=1e-9):
    rays = [np.asarray(v, complex) / np.linalg.norm(v) for B in alice for v in B]
    slots = [(x, o) for x in range(len(alice)) for o in range(3)]
    lines = []
    for a, b in itertools.combinations(rays, 2):
        c = np.conj(np.cross(a, b)); n = np.linalg.norm(c)
        if n < 1e-9:
            continue
        c = c / n
        if not any(abs(abs(np.vdot(c, d)) - 1) < 1e-9 for d in lines):
            lines.append(c)
    distinct = []
    for a in rays:
        if not any(abs(abs(np.vdot(a, d)) - 1) < 1e-9 for d in distinct):
            distinct.append(a)
    # orth[l][s]: line l orthogonal to slot s ; par[r][s]: distinct ray r parallel to slot s
    orth = np.array([[abs(np.vdot(rays[s], l)) < tol for s in range(len(rays))] for l in lines])
    par = np.array([[abs(abs(np.vdot(rays[s], d)) - 1) < tol for s in range(len(rays))] for d in distinct])
    return rays, slots, lines, distinct, orth, par


def eligible(T_words, slots, orth, par):
    # word w: tuple of outcomes; slot index of (x, w[x]) is 3x + w[x]
    Ls = [l for l in range(orth.shape[0]) if all(any(orth[l, 3 * x + w[x]] for x in range(len(w))) for w in T_words)]
    Ps = [r for r in range(par.shape[0]) if all(any(par[r, 3 * x + w[x]] for x in range(len(w))) for w in T_words)]
    return Ls, Ps


def dual_cert(lines, distinct, Ls, Ps):
    import cvxpy as cp
    H = cp.Variable((3, 3), hermitian=True)
    cons = [H << np.eye(3), H >> -np.eye(3)]
    Us = []
    for r in Ps:
        a = distinct[r]
        _, _, vh = np.linalg.svd(a.conj()[None, :])
        U = np.array([vh[1].conj(), vh[2].conj()]).T
        Us.append(U)
        cons.append(U.conj().T @ H @ U >> 0)
    for l in Ls:
        v = lines[l]
        cons.append(cp.real(v.conj() @ H @ v) >= 0)
    prob = cp.Problem(cp.Minimize(cp.real(cp.trace(H))), cons)
    prob.solve(solver=cp.CLARABEL)
    if H.value is None:
        return None
    Hv = (H.value + H.value.conj().T) / 2
    slack = [np.real(lines[l].conj() @ Hv @ lines[l]) for l in Ls] + \
            [np.linalg.eigvalsh(U.conj().T @ Hv @ U).min() for U in Us]
    viol = max(0.0, -min(slack)) if slack else 0.0
    eps = viol + 1e-10
    tr = np.real(np.trace(Hv)) + 3 * eps
    return {'trace_shifted': float(tr), 'viol': float(viol), 'nL': len(Ls), 'nP': len(Ps), 'status': prob.status}


def main():
    from common import alice_from, popcount
    from evaluator import Config
    from cover import maximal_masks
    from pysat.solvers import Solver
    from pysat.card import CardEnc, EncType
    recs = [json.loads(l) for l in open(os.path.join(SURV, 'results', 'completion_e57_six.jsonl'))]
    out = []
    for r in recs:
        idx = r['idx']
        if r.get('min_real') != 9:
            continue
        t0 = time.time()
        alice = alice_from('e57', idx)
        C = Config(alice)
        nb = len(C.words)
        ms = C.candidate_masks(include_free=True)          # conservative superset
        mm = maximal_masks(list(ms))
        res = {'idx': idx, 'n_cons_maximal_masks': len(mm)}
        # (a)
        rows = []
        for p in r['partial']:
            S = p['S']; Sm = sum(1 << w for w in S)
            best = max(popcount(m & Sm) for m in mm)
            # is the best mask free-type?
            kinds = sorted(set(ms[m][0] for m in mm if popcount(m & Sm) == best))
            rows.append({'surv': len(S), 'reported_largest': p['largest_excludable'],
                         'bb_complete': p['bb_complete'], 'max_cons_proj_intersection': best,
                         'kinds_of_best': kinds,
                         'covered_check': nb - len(S) == p['covered']})
        res['a_rows'] = rows
        # (b) SAT: <= 6 masks hitting all stored cores
        cores = r['cores']
        nmask = len(mm)
        clauses = []
        for c in cores:
            cm = sum(1 << w for w in c)
            cl = [j + 1 for j in range(nmask) if mm[j] & cm]
            clauses.append(cl)
        res['empty_core_clauses'] = sum(1 for c in clauses if not c)
        for k in (6, 7, 8):
            card = CardEnc.atmost(lits=list(range(1, nmask + 1)), bound=k, top_id=nmask, encoding=EncType.seqcounter)
            with Solver(name='cadical195', bootstrap_with=clauses + card.clauses) as s:
                sat = s.solve()
                model = s.get_model() if sat else None
            res['sat_le_%d' % k] = bool(sat)
            if sat and k == 6:
                ch = [j for j in range(nmask) if model[j] > 0]
                u = 0
                for j in ch:
                    u |= mm[j]
                res['sat6_cover_kinds'] = [ms[mm[j]][0] for j in ch]
                res['sat6_survivors'] = [w for w in range(nb) if not (u >> w) & 1]
        # (c) independent dual certificates for every stored core
        rays, slots, lines, distinct, orth, par = own_generators(alice)
        res['own_nlines'] = len(lines); res['own_ndistinct'] = len(distinct)
        certs = []
        for c in cores:
            Tw = [C.words[w] for w in c]
            Ls, Ps = eligible(Tw, slots, orth, par)
            d = dual_cert(lines, distinct, Ls, Ps)
            certs.append(d)
        ok = [d is not None and d['trace_shifted'] < -1e-6 for d in certs]
        res['cores_total'] = len(cores)
        res['cores_certified'] = int(sum(ok))
        res['cert_worst_trace'] = max(d['trace_shifted'] for d in certs if d is not None) if certs else None
        res['cert_max_viol'] = max(d['viol'] for d in certs if d is not None) if certs else None
        res['uncertified_cores'] = [c for c, o in zip(cores, ok) if not o]
        res['time'] = time.time() - t0
        out.append(res)
        print(json.dumps({k: v for k, v in res.items() if k not in ('a_rows', 'sat6_survivors')}), flush=True)
        for row in rows:
            print('   ', row, flush=True)
        json.dump(out, open(os.path.join(OUT, 'check_stored.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
