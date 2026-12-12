#!/usr/bin/env python3
"""Metric-power closure with coincidence and non-coincidence premises (track M2).

Extends track B1's combinatorial closure (attack/exact/certify/exact_engine.Closure, imported
read-only) by two kinds of premise taken from a SAT assignment of the coincident-ray model:
  coincidence      c(u, v):  u = lambda K^0 v          -> base fact PROP(u, v, 0), rule 'coinc'
  non-coincidence  not c(u, v):  u, v independent      -> independence justification 'noncoinc'
                                                          in the common-perpendicular rule (j = 0),
                                                          and contradiction 'noncoinc' when the
                                                          closure derives PROP(u, v, 0).
No global distinct-ray assumption is used (distinct_rays=False).  A certificate is a list of
facts; check_coinc.py re-checks it with exact integer bookkeeping (standard library only).
A certificate proves:  there is no Hermitian PD K and nonzero X_{x,i} (K-orthogonal within each
setting) with u^* v = 0 on the core's edges, u ~ v on its coincidences and u !~ v on its
non-coincidences.  Its blocking clause is therefore valid in the coincident-ray model.
"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
CERTIFY = os.path.join(ROOT, 'attack', 'exact', 'certify')
if CERTIFY not in sys.path:
    sys.path.insert(0, CERTIFY)

import exact_engine as E  # noqa: E402


def tpair(p):
    return tuple(sorted((tuple(p[0]), tuple(p[1]))))


class CClosure(E.Closure):
    def __init__(self, P, edges, coinc=(), noncoinc=(), power_limit=E.POWER_LIMIT):
        self.noncoinc = {frozenset(tpair(p)) for p in noncoinc}
        self._coinc = [tpair(p) for p in coinc]
        super().__init__(P, [tpair(p) for p in edges], distinct_rays=False, power_limit=power_limit)
        for u, v in self._coinc:
            assert u[0] != v[0]
            self.add_prop(u, v, 0, 'coinc', [])

    def add_prop(self, a, b, k, rule, prem, extra=None):
        new = super().add_prop(a, b, k, rule, prem, extra)
        if new and k == 0 and a != b and self.contra is None and frozenset((a, b)) in self.noncoinc:
            self.contra = {'rule': 'noncoinc', 'fact': self.prop[(a, b, 0)]}
        return new

    def indep(self, b, c, j):
        r = super().indep(b, c, j)
        if r is not None:
            return r
        if j == 0 and b != c and frozenset((b, c)) in self.noncoinc:
            return {'kind': 'noncoinc'}
        return None


def certify_comb(P, edges, coinc=(), noncoinc=(), power_limit=E.POWER_LIMIT):
    """Return (cert, used) or (None, None).  used = dict(E=..., C=..., N=...) of premises actually used."""
    cl = CClosure(P, edges, coinc, noncoinc, power_limit)
    contra = cl.saturate()
    if contra is None:
        return None, None
    ids = cl.needed(E.contra_roots(contra))
    usedE, usedC, usedN = set(), set(), set()
    for i in ids:
        f = cl.facts[i]
        if f['rule'] == 'edge':
            usedE.add(tpair((f['a'], f['b'])))
        elif f['rule'] == 'coinc':
            usedC.add(tpair((f['a'], f['b'])))
        ind = f.get('indep')
        if ind and ind.get('kind') == 'noncoinc':
            usedN.add(tpair(f['pair']))
    if contra['rule'] == 'noncoinc':
        f = cl.facts[contra['fact']]
        usedN.add(tpair((f['a'], f['b'])))
    facts = E.facts_json(cl, ids)
    used = {'E': sorted(usedE), 'C': sorted(usedC), 'N': sorted(usedN)}
    cert = {'method': 'combinatorial', 'model': 'coincident-ray steered-basis model (track M2)', 'P': P,
            'edges': [[list(u), list(v)] for u, v in used['E']],
            'coincidences': [[list(u), list(v)] for u, v in used['C']],
            'noncoincidences': [[list(u), list(v)] for u, v in used['N']],
            'assumptions': {'distinct_rays': False, 'schmidt_rank': 3},
            'power_limit': power_limit, 'facts': facts, 'contradiction': contra}
    return cert, used


def core_filter(P, used, power_limit=E.POWER_LIMIT, order=('N', 'C', 'E')):
    """Deletion filter (monotone oracle) over the used premises; non-coincidences are dropped first."""
    cur = {k: list(v) for k, v in used.items()}
    cert, u2 = certify_comb(P, cur['E'], cur['C'], cur['N'], power_limit)
    assert cert is not None
    cur = u2
    for key in order:
        for p in list(cur[key]):
            if p not in cur[key]:
                continue
            trial = {k: [q for q in v if not (k == key and q == p)] for k, v in cur.items()}
            c2, u3 = certify_comb(P, trial['E'], trial['C'], trial['N'], power_limit)
            if c2 is not None:
                cert, cur = c2, u3
    return cert, cur


def certify_alg(P, edges, coinc=(), max_D=8, time_limit=60.0, budget=120.0, pf_max_D=10,
                power_limit=E.POWER_LIMIT):
    """Algebraic (Positivstellensatz) certificate with edges and coincidences as premises (no
    non-coincidences).  Uses track B1's algebraic engine on the extended closure.  Returns
    (cert, used) or (None, None)."""
    import time as _t
    edges = [tpair(p) for p in edges]
    coinc = [tpair(p) for p in coinc]
    cl = CClosure(P, edges, coinc, [], power_limit)
    contra = cl.saturate()
    if contra is not None:
        return certify_comb(P, edges, coinc, [], power_limit)
    for pf, mD in ((False, max_D), (True, pf_max_D)):
        if pf and not pf_max_D:
            continue
        cert = E.certify_algebraic(P, edges, cl, max_D=mD, time_limit=time_limit,
                                   deadline=_t.time() + budget, phase_fix=pf)
        E.PHASE_FIX[0] = False
        if cert is not None:
            usedE, usedC = set(), set()
            for f in cert['facts']:
                if f['rule'] == 'edge':
                    usedE.add(tpair((f['a'], f['b'])))
                elif f['rule'] == 'coinc':
                    usedC.add(tpair((f['a'], f['b'])))
            assert not cert['assumptions'].get('distinct_rays')
            cert['model'] = 'coincident-ray steered-basis model (track M2)'
            cert['edges'] = [[list(u), list(v)] for u, v in sorted(usedE)]
            cert['coincidences'] = [[list(u), list(v)] for u, v in sorted(usedC)]
            cert['noncoincidences'] = []
            return cert, {'E': sorted(usedE), 'C': sorted(usedC), 'N': []}
    return None, None


def core_filter_full(P, E_all, C_all, N_all, power_limit=E.POWER_LIMIT):
    """Exact core with as few non-coincidence premises as the closure allows, relative to ALL
    edges/coincidences of the candidate:  (1) try N = {};  (2) otherwise start from the premises
    used with N_all and drop non-coincidences one by one while keeping every edge/coincidence
    available;  (3) deletion filter over the used coincidences, then edges (N fixed).
    Returns (cert, used) or (None, None)."""
    E_all = [tpair(p) for p in E_all]
    C_all = [tpair(p) for p in C_all]
    cert, used = certify_comb(P, E_all, C_all, [], power_limit)
    if cert is None:
        cert, used = certify_comb(P, E_all, C_all, N_all, power_limit)
        if cert is None:
            return None, None
        for p in list(used['N']):
            if p not in used['N']:
                continue
            trial = [q for q in used['N'] if q != p]
            c2, u2 = certify_comb(P, E_all, C_all, trial, power_limit)
            if c2 is not None:
                cert, used = c2, u2
    cur = {k: list(v) for k, v in used.items()}
    for key in ('C', 'E'):
        for p in list(cur[key]):
            if p not in cur[key]:
                continue
            trial = {k: [q for q in v if not (k == key and q == p)] for k, v in cur.items()}
            c2, u3 = certify_comb(P, trial['E'], trial['C'], trial['N'], power_limit)
            if c2 is not None:
                cert, cur = c2, u3
    return cert, cur
