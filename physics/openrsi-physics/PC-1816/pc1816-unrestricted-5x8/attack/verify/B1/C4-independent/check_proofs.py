#!/usr/bin/env python3
"""Standalone checker for the contradiction proofs emitted by mpc_closure.py.

Each step must be one of the rule instances below, with every premise
established by an earlier step.  Soundness of each rule (v nonzero in C^3,
K Hermitian positive definite, so every integer power K^e is Hermitian
positive definite):

 base_self    P(a,a,0)                         v_a = 1 * K^0 v_a
 base_setting O(a,b,1), a != b same setting    steered vectors K-orthogonal
 base_edge    O(a,b,0) for an input edge       input orthogonality
 sym          O(b,a,m) => O(a,b,m)             conj(v_b^* K^m v_a) = v_a^* K^m v_b
              P(b,a,-k) => P(a,b,k)            v_b = l K^-k v_a  =>  v_a = l^-1 K^k v_b
 T            P(a,b,k), O(b,c,q) => O(a,c,q-k) v_a^* K^(q-k) v_c = conj(l) v_b^* K^q v_c
 C            P(a,b,k), P(b,c,l) => P(a,c,k+l) substitute
 X            O(a,b,m),O(a,c,n),O(d,b,p),O(d,c,q), n-m = q-p = j, b != c, and
              v_b, K^j v_c independent  =>  P(a,d,p-m).
              K^m v_a and K^p v_d are nonzero and Hermitian-orthogonal to both
              v_b and K^j v_c, whose orthogonal complement is a line in C^3.
              Independence witness: O(b,c,r) for some r (if v_b = l K^j v_c
              then v_b^* K^r v_c = conj(l) v_c^* K^(j+r) v_c != 0), or
              'DISTINCT_J0' (j = 0 and the distinct-ray assumption).
 POS          O(a,b,m), P(a,b,k) => false      v_a^* K^m v_b = conj(l) v_b^* K^(k+m) v_b > 0
 DIST         P(a,b,0), a != b => false        only under the distinct-ray assumption
"""
import json
import sys


def check_proof(core_edges, proof, distinct_allowed):
    edges = set()
    for (u, v) in core_edges:
        edges.add((tuple(u), tuple(v)))
        edges.add((tuple(v), tuple(u)))
    est = set()
    used_distinct = False

    def F(x):
        return (x[0], tuple(x[1]), tuple(x[2]), x[3])

    for fact, why in proof['steps']:
        f = F(fact)
        kind, a, b, e = f
        rule = why[0]
        prem = [F(p) for p in why[1:] if isinstance(p, list) and p and p[0] in ('O', 'P')]
        for p in prem:
            assert p in est, ('premise not established', f, p)
        if rule == 'base_self':
            assert kind == 'P' and a == b and e == 0
        elif rule == 'base_setting':
            assert kind == 'O' and a != b and a[0] == b[0] and e == 1
        elif rule == 'base_edge':
            assert kind == 'O' and e == 0 and (a, b) in edges
        elif rule == 'sym':
            (pk, pa, pb, pe), = prem
            assert pk == kind and pa == b and pb == a
            assert pe == (e if kind == 'O' else -e)
        elif rule == 'T':
            (k1, a1, b1, kk), (k2, b2, c2, q) = prem
            assert k1 == 'P' and k2 == 'O' and b1 == b2
            assert kind == 'O' and a == a1 and b == c2 and e == q - kk
        elif rule == 'C':
            (k1, a1, b1, kk), (k2, b2, c2, ll) = prem
            assert k1 == 'P' and k2 == 'P' and b1 == b2
            assert kind == 'P' and a == a1 and b == c2 and e == kk + ll
        elif rule == 'X':
            assert len(prem) in (4, 5)
            (o1, a1, b1, m), (o2, a2, c1, n), (o3, d1, b2, p), (o4, d2, c2, q) = prem[:4]
            assert o1 == o2 == o3 == o4 == 'O'
            assert a1 == a2 and d1 == d2 and b1 == b2 and c1 == c2 and b1 != c1
            j = n - m
            assert q - p == j
            if len(prem) == 5:
                ow, wb, wc, _ = prem[4]
                assert ow == 'O' and {wb, wc} == {b1, c1}, 'bad witness'
            else:
                assert why[-1] == ['DISTINCT_J0'], 'missing witness'
                assert distinct_allowed and j == 0
                used_distinct = True
            assert kind == 'P' and a == a1 and b == d1 and e == p - m
        else:
            raise AssertionError('unknown rule %r' % rule)
        est.add(f)

    c = proof['contradiction']
    if c[0] == 'POS':
        fo, fp = F(c[1]), F(c[2])
        assert fo in est and fp in est
        assert fo[0] == 'O' and fp[0] == 'P' and fo[1] == fp[1] and fo[2] == fp[2]
    elif c[0] == 'DIST':
        fp = F(c[1])
        assert fp in est and fp[0] == 'P' and fp[3] == 0 and fp[1] != fp[2]
        assert distinct_allowed
        used_distinct = True
    else:
        raise AssertionError('unknown contradiction')
    return used_distinct, len(proof['steps'])


if __name__ == '__main__':
    state = json.load(open(sys.argv[1]))['cores']
    proofs = json.load(open(sys.argv[2]))
    summary = {}
    for mode in ('distinct', 'coincident'):
        block = proofs[mode]
        ok = []
        use = []
        lens = []
        for i in block['flagged']:
            pr = block['proofs'][str(i)]
            ud, n = check_proof(state[i], pr, distinct_allowed=(mode == 'distinct'))
            assert ud == pr['uses_distinct']
            ok.append(i)
            lens.append(n)
            if ud:
                use.append(i)
        summary[mode] = {'verified': ok, 'count': len(ok), 'proofs_using_distinct': use,
                         'max_steps': max(lens) if lens else 0}
        print(mode, 'verified', len(ok), 'proofs; using distinct assumption:', use,
              'max steps', max(lens) if lens else 0)
    if len(sys.argv) > 3:
        json.dump(summary, open(sys.argv[3], 'w'), indent=1)
