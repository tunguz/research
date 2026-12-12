#!/usr/bin/env python3
"""Adversarial check of claim C4 (track C2, survivor-driven completion on 16
E57 six-basis orbits, G = I).  Single process.  Writes only into this folder.

Stages (results checkpointed to verify_c4.json):
  A. Independent re-derivation (own geometry code, NOT povm_check.Cone) of
     the generator eligibilities, and a dual certificate H for every stored
     CEGAR core of the 5 Cabello-type orbits and for every single-bad word of
     the 11 others:  H Hermitian, l^+ H l >= 0 on every eligible special line,
     U^+ H U >= 0 on every eligible plane a^perp, tr H < 0.  After solving the
     dual SDP the certificate is repaired by H + |delta| I (delta = worst
     slack) and accepted only if the repaired trace is < -1e-6 (floating-point
     certificate with explicit margin).
  B. Same dual test on every stored survivor set S of the 114 partial covers
     (independent check of 'povm_completes = False').
  C. Hitting-set re-check of the CEGAR verdict with CONSERVATIVE projective
     masks (every free triple counted, no numerical realizability filter):
     minimum number of masks meeting every stored core (HiGHS MILP and
     CaDiCaL SAT with an at-most-6 cardinality constraint).
  D. Negative control for the dual checker: word sets known to be POVM
     excludable (exclusion masks of single projective bases) must NOT be
     certified.
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import itertools
import json
import sys
import time
import warnings

import numpy as np

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
SURV = os.path.join(ROOT, 'attack', 'povm', 'survivors')
sys.path.insert(0, os.path.join(ROOT, 'search'))
import library_sweep as LS          # noqa: E402  (ray library only)

OUT = os.path.join(HERE, 'verify_c4.json')
TOL = 1e-9


# ------------------------------------------------------------------ geometry
def nrm(v):
    v = np.asarray(v, dtype=complex)
    return v / np.linalg.norm(v)


class Geo:
    """Independent re-implementation of the generator structure."""

    def __init__(self, alice):
        self.m = len(alice)
        self.rays = [nrm(v) for B in alice for v in B]
        self.words = list(itertools.product(*[range(len(B)) for B in alice]))
        # ray classes (parallel rays identified)
        self.reps, self.cls = [], []
        for a in self.rays:
            for c, r in enumerate(self.reps):
                if abs(abs(np.vdot(a, r)) - 1) < TOL:
                    self.cls.append(c)
                    break
            else:
                self.reps.append(a)
                self.cls.append(len(self.reps) - 1)
        # special lines: common perpendiculars of non-parallel ray pairs
        self.lines = []
        for i, j in itertools.combinations(range(len(self.reps)), 2):
            c = np.conj(np.cross(self.reps[i], self.reps[j]))
            n = np.linalg.norm(c)
            if n < 1e-12:
                continue
            c = c / n
            if not any(abs(abs(np.vdot(c, d)) - 1) < TOL for d in self.lines):
                self.lines.append(c)
        # incidences
        self.line_slots = [frozenset(s for s, a in enumerate(self.rays) if abs(np.vdot(a, l)) < TOL)
                           for l in self.lines]
        # plane bases
        from scipy.linalg import null_space
        self.U = [null_space(r.conj()[None, :]) for r in self.reps]

    def word_slots(self, w):
        return [3 * x + w[x] for x in range(self.m)]

    def eligible(self, T):
        """Eligible special lines (kill every word of T) and planes."""
        wsl = [set(self.word_slots(self.words[i])) for i in T]
        L = [q for q, inc in enumerate(self.line_slots) if all(inc & ws for ws in wsl)]
        wcl = [set(self.cls[s] for s in ws) for ws in wsl]
        P = [c for c in range(len(self.reps)) if all(c in wc for wc in wcl)]
        return L, P

    def dual_cert(self, T):
        """min tr H over the dual cone (-I <= H <= I); returns repaired trace."""
        import cvxpy as cp
        L, P = self.eligible(T)
        H = cp.Variable((3, 3), hermitian=True)
        cons = [H >> -np.eye(3), H << np.eye(3)]
        for q in L:
            l = self.lines[q]
            cons.append(cp.real(l.conj() @ H @ l) >= 0)
        for c in P:
            U = self.U[c]
            cons.append(U.conj().T @ H @ U >> 0)
        prob = cp.Problem(cp.Minimize(cp.real(cp.trace(H))), cons)
        try:
            prob.solve(solver=cp.CLARABEL)
        except Exception:
            try:
                prob.solve(solver=cp.SCS, eps=1e-9)
            except Exception as e:
                return {'ok': False, 'err': str(e)[:100], 'nL': len(L), 'nP': len(P)}
        if H.value is None:
            return {'ok': False, 'err': prob.status, 'nL': len(L), 'nP': len(P)}
        Hn = (H.value + H.value.conj().T) / 2
        sl = [float(np.real(self.lines[q].conj() @ Hn @ self.lines[q])) for q in L]
        sl += [float(np.linalg.eigvalsh(self.U[c].conj().T @ Hn @ self.U[c]).min()) for c in P]
        delta = min(sl) if sl else 0.0
        H2 = Hn + max(0.0, -delta) * np.eye(3)
        tr2 = float(np.real(np.trace(H2)))
        return {'ok': tr2 < -1e-6, 'trace_raw': float(np.real(np.trace(Hn))), 'worst_slack': delta,
                'trace_repaired': tr2, 'nL': len(L), 'nP': len(P), 'status': prob.status}


def alice_of(idx):
    LS.init('e57')
    return [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]


# ------------------------------------------------------------------ masks
def conservative_masks(alice):
    from evaluator import Config
    from cover import maximal_masks
    C = Config(alice)
    ms = C.candidate_masks(include_free=True)        # all free triples kept
    return maximal_masks(list(ms)), C, ms


def min_hitting(masks, cores, nb):
    """Minimum number of masks such that every core meets the union."""
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    n = len(masks)
    rows = []
    for core in cores:
        cm = 0
        for w in core:
            cm |= 1 << w
        rows.append([j for j, m in enumerate(masks) if m & cm])
    if any(len(r) == 0 for r in rows):
        return {'min': None, 'reason': 'a core meets no mask', 'n_masks': n}
    A = lil_matrix((len(rows), n))
    for i, r in enumerate(rows):
        for j in r:
            A[i, j] = 1
    res = milp(c=np.ones(n), constraints=LinearConstraint(A.tocsr(), 1, np.inf),
               integrality=np.ones(n), bounds=Bounds(0, 1), options={'time_limit': 300})
    out = {'n_masks': n, 'milp_status': int(res.status),
           'min': (int(round(res.fun)) if res.x is not None else None),
           'milp_dual_bound': getattr(res, 'mip_dual_bound', None)}
    # SAT cross-check: at most 6 masks hitting all cores
    from pysat.card import CardEnc, EncType
    from pysat.solvers import Solver
    lits = list(range(1, n + 1))
    enc = CardEnc.atmost(lits=lits, bound=6, top_id=n, encoding=EncType.seqcounter)
    with Solver(name='cadical195', bootstrap_with=enc.clauses) as s:
        for r in rows:
            s.add_clause([j + 1 for j in r])
        out['sat_atmost6'] = bool(s.solve())
    return out


def main():
    t0 = time.time()
    res = {}
    if os.path.exists(OUT):
        res = json.load(open(OUT))
    recs = [json.loads(l) for l in open(os.path.join(SURV, 'results', 'completion_e57_six.jsonl'))]
    for r in recs:
        key = '-'.join(map(str, r['idx']))
        if key in res and res[key].get('done'):
            continue
        alice = alice_of(r['idx'])
        G = Geo(alice)
        nb = len(G.words)
        d = {'idx': r['idx'], 'cabello_type': r['cegar']['single_bad'] == 0,
             'n_lines': len(G.lines), 'n_planes': len(G.reps)}
        # A. cores
        cert = []
        for core in r['cores']:
            c = G.dual_cert(core)
            cert.append((len(core), c['ok'], c.get('trace_repaired'), c.get('worst_slack')))
        d['cores_total'] = len(cert)
        d['cores_certified'] = sum(1 for x in cert if x[1])
        d['cores_failed'] = [[r['cores'][i], cert[i]] for i in range(len(cert)) if not cert[i][1]][:10]
        d['cores_worst_trace'] = max((x[2] for x in cert if x[2] is not None), default=None)
        # B. survivor sets of the partial covers
        sv = []
        for p in r['partial']:
            c = G.dual_cert(p['S'])
            sv.append({'survivors': p['survivors'], 'certified_non_excludable': c['ok'],
                       'trace_repaired': c.get('trace_repaired'), 'bb_complete': p['bb_complete'],
                       'largest_excludable_reported': p['largest_excludable']})
        d['partial_covers'] = len(sv)
        d['partial_certified'] = sum(1 for x in sv if x['certified_non_excludable'])
        d['partial_rows'] = sv
        # C. hitting set with conservative masks
        masks, C, ms = conservative_masks(alice)
        assert [tuple(w) for w in C.words] == G.words
        if os.environ.get('C4_HIT') == '1':
            d['hitting_conservative'] = min_hitting(masks, r['cores'], nb)
        else:
            d['hitting_conservative'] = 'skipped (covered by cegar_controls.py conservative CEGAR)'
        # D. negative control: the 5 largest NON-free projective masks (kinds
        #    ii/iii/iv, realizable by construction) are excludable sets
        from cover import popcount
        nonfree = sorted([m for m, kv in ms.items() if kv[0] != 'v'], key=popcount, reverse=True)
        neg = []
        for m in nonfree[:5]:
            T = [i for i in range(nb) if (m >> i) & 1]
            c = G.dual_cert(T)
            neg.append({'size': len(T), 'certified (should be False)': c['ok'],
                        'trace_raw': c.get('trace_raw')})
        d['negative_control'] = neg
        d['done'] = True
        d['time'] = time.time() - t0
        res[key] = d
        json.dump(res, open(OUT, 'w'), indent=1)
        print(key, 'cores %d/%d' % (d['cores_certified'], d['cores_total']),
              'S %d/%d' % (d['partial_certified'], d['partial_covers']),
              'hit', d['hitting_conservative'], 'neg', [x['certified (should be False)'] for x in neg],
              '%.0fs' % (time.time() - t0), flush=True)
    print('done %.0fs' % (time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
