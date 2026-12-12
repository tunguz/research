#!/usr/bin/env python3
"""Extended (still sound) metric-power closure: mp_engine.Closure plus two rules absent from
the followup checker.  Used only to probe whether 'no metric-power certificate' is
method-relative; claim C2 itself concerns find_obstruction's rule set.

  ROOT  P(a,a,k), k != 0 => P(a,a,1).
        K^k a = mu a with K Hermitian PD: write K = sum_i lam_i E_i (distinct lam_i > 0); then
        (lam_i^k - mu) E_i a = 0, and lam -> lam^k is injective on (0, inf), so a lies in one
        eigenspace of K.
  VAND  O(a,b,m1), O(a,b,m2), O(a,b,m3) with distinct m's => O(a,b,j) for every j.
        a^H K^m b = sum_i lam_i^m c_i over r <= 3 distinct eigenvalues (c_i = a^H E_i b).  The
        generalized Vandermonde matrix [lam_i^(m_j)] with distinct positive nodes and distinct
        real exponents has every r x r minor nonzero (strictly totally positive after
        ordering), so all c_i = 0.
"""
from mp_engine import Closure


class ClosureExt(Closure):
    def one_round(self):
        added = super().one_round()
        cand = []
        for (a, b), d in list(self.Pf.items()):
            if a == b and 1 not in d:
                ks = [k for k in d if k != 0]
                if ks:
                    k = min(ks, key=abs)
                    cand.append(('P', a, a, 1, 'ROOT', (d[k],), {'a': a, 'k': k}))
        for (a, b), d in list(self.O.items()):
            if len(d) >= 3:
                ms = sorted(d, key=abs)[:3]
                for j in range(-self.L, self.L + 1):
                    if j not in d:
                        cand.append(('O', a, b, j, 'VAND', tuple(d[m] for m in ms),
                                     {'a': a, 'b': b, 'ms': ms, 'j': j}))
        for kind, a, b, e, rule, prem, inst in cand:
            if kind == 'O':
                added += self._addO(a, b, e, rule, prem, inst)
            else:
                added += self._addP(a, b, e, rule, prem, inst)
        return added


def check_ext_step(s, prem_facts, Ofact, Pfact):
    """Extra rule checks for proof_check (returns (want_prem, concl) or None)."""
    I = s['inst']
    if s['rule'] == 'ROOT':
        if int(I['k']) == 0:
            return None
        return [Pfact(I['a'], I['a'], I['k'])], Pfact(I['a'], I['a'], 1)
    if s['rule'] == 'VAND':
        ms = [int(m) for m in I['ms']]
        if len(set(ms)) != 3:
            return None
        return [Ofact(I['a'], I['b'], m) for m in ms], Ofact(I['a'], I['b'], I['j'])
    return None
