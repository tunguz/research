#!/usr/bin/env python3
"""Stand-alone checker for metric-power contradiction proofs (verifier A3/C2-independent).

Does not import the engine.  Each proof step states a fact and an instantiation of one rule;
the checker recomputes the conclusion and the premise facts from the instantiation with
integer arithmetic and compares.  Semantics (v_a nonzero in C^3, K Hermitian PD):
  O(a,b,e): v_a^H K^e v_b = 0 (unordered pair);  P(a,b,k): v_a = lam K^k v_b, lam != 0.
Soundness of each rule:
  AX_SELF  P(a,a,0).
  AX_SET   O(a,b,1), a != b same setting: steered basis vectors are K-orthogonal.
  AX_EDGE  O(a,b,0) for an input edge: cross-setting Hermitian orthogonality.
  SYM      v_a = lam K^k v_b  =>  v_b = lam^-1 K^-k v_a.
  TRANS    v_b = lam^-1 K^-k v_a, so v_b^H = conj(lam^-1) v_a^H K^-k and
           0 = v_b^H K^q v_c = conj(lam^-1) v_a^H K^(q-k) v_c.
  COMP     v_a = lam K^k v_b, v_b = mu K^l v_c  =>  v_a = lam mu K^(k+l) v_c.
  PERP     w1 = K^m v_a, w2 = K^p v_d are nonzero and both Hermitian-orthogonal to v_b and to
           K^(n-m) v_c  (w1^H K^(n-m) v_c = v_a^H K^n v_c; w2^H K^(n-m) v_c = v_d^H K^(p2) v_c with
           p2 = p+n-m).  If v_b, K^(n-m) v_c are independent the common perpendicular in C^3 is a
           single line, so w1 = mu w2, i.e. v_a = mu K^(p-m) v_d.  Independence: if
           v_b = nu K^t v_c then v_b^H K^r v_c = conj(nu) v_c^H K^(t+r) v_c != 0, contradicting a
           premise O(b,c,r); or t = 0 and b != c under the distinct-ray assumption.
  POS      v_a = lam K^k v_b gives v_a^H K^m v_b = conj(lam) v_b^H K^(m+k) v_b != 0.
  DIST     P(a,b,0), a != b: v_a, v_b span the same ray (excluded by the distinct-ray assumption).
"""
import json
import sys


def V(u):
    return (int(u[0]), int(u[1]))


def Ofact(a, b, e):
    a, b = V(a), V(b)
    return ('O',) + ((a, b) if a <= b else (b, a)) + (int(e),)


def Pfact(a, b, k):
    return ('P', V(a), V(b), int(k))


def step_fact(s):
    if s['kind'] == 'O':
        return Ofact(s['a'], s['b'], s['e'])
    if s['kind'] == 'P':
        return Pfact(s['a'], s['b'], s['e'])
    raise ValueError('unknown kind')


def check_proof(edges, distinct, proof, nsettings=None, ext=False):
    """ext=True also accepts ROOT and VAND (see mp_engine_ext.py for their soundness)."""
    edgeset = set()
    for u, v in edges:
        u, v = V(u), V(v)
        if u == v or u[0] == v[0]:
            return False, 'edge inside a setting or loop'
        edgeset.add(frozenset((u, v)))

    facts = []

    def okv(u):
        u = V(u)
        return 0 <= u[1] <= 2 and u[0] >= 0 and (nsettings is None or u[0] < nsettings)

    for idx, s in enumerate(proof['steps']):
        r, I, pr = s['rule'], s['inst'], s['prem']
        if any((not isinstance(p, int)) or p < 0 or p >= idx for p in pr):
            return False, 'step %d: premise index not earlier' % idx
        prem = [facts[p] for p in pr]
        for key in ('a', 'b', 'c', 'd'):
            if key in I and not okv(I[key]):
                return False, 'step %d: bad vertex' % idx
        if r == 'AX_SELF':
            want_prem, concl = [], Pfact(I['a'], I['a'], 0)
        elif r == 'AX_SET':
            a, b = V(I['a']), V(I['b'])
            if not (a[0] == b[0] and a != b):
                return False, 'step %d: AX_SET not within one setting' % idx
            want_prem, concl = [], Ofact(a, b, 1)
        elif r == 'AX_EDGE':
            a, b = V(I['a']), V(I['b'])
            if frozenset((a, b)) not in edgeset:
                return False, 'step %d: AX_EDGE not an input edge' % idx
            want_prem, concl = [], Ofact(a, b, 0)
        elif r == 'SYM':
            want_prem = [Pfact(I['a'], I['b'], I['k'])]
            concl = Pfact(I['b'], I['a'], -int(I['k']))
        elif r == 'TRANS':
            want_prem = [Pfact(I['a'], I['b'], I['k']), Ofact(I['b'], I['c'], I['q'])]
            concl = Ofact(I['a'], I['c'], int(I['q']) - int(I['k']))
        elif r == 'COMP':
            want_prem = [Pfact(I['a'], I['b'], I['k']), Pfact(I['b'], I['c'], I['l'])]
            concl = Pfact(I['a'], I['c'], int(I['k']) + int(I['l']))
        elif r == 'PERP':
            a, b, c, d = V(I['a']), V(I['b']), V(I['c']), V(I['d'])
            m, n, p, p2 = int(I['m']), int(I['n']), int(I['p']), int(I['p2'])
            if b == c:
                return False, 'step %d: PERP with b == c' % idx
            if p2 - p != n - m:
                return False, 'step %d: PERP exponent differences disagree' % idx
            want_prem = [Ofact(a, b, m), Ofact(a, c, n), Ofact(d, b, p), Ofact(d, c, p2)]
            if I['ind'] == 'orth':
                want_prem.append(Ofact(b, c, I['r']))
            elif I['ind'] == 'distinct':
                if not distinct or n != m:
                    return False, 'step %d: PERP distinct-ray independence not allowed' % idx
            else:
                return False, 'step %d: unknown independence justification' % idx
            concl = Pfact(a, d, p - m)
        elif ext and r == 'ROOT':
            if int(I['k']) == 0:
                return False, 'step %d: ROOT with k = 0' % idx
            want_prem, concl = [Pfact(I['a'], I['a'], I['k'])], Pfact(I['a'], I['a'], 1)
        elif ext and r == 'VAND':
            ms = [int(m) for m in I['ms']]
            if len(set(ms)) != 3:
                return False, 'step %d: VAND needs three distinct exponents' % idx
            want_prem = [Ofact(I['a'], I['b'], m) for m in ms]
            concl = Ofact(I['a'], I['b'], I['j'])
        else:
            return False, 'step %d: unknown rule %s' % (idx, r)
        if prem != want_prem:
            return False, 'step %d (%s): premises do not match instantiation' % (idx, r)
        if step_fact(s) != concl:
            return False, 'step %d (%s): conclusion mismatch %r vs %r' % (idx, r, step_fact(s), concl)
        facts.append(concl)

    fin = proof['contradiction']
    I, pr = fin['inst'], fin['prem']
    if any((not isinstance(p, int)) or p < 0 or p >= len(facts) for p in pr):
        return False, 'final: bad premise index'
    prem = [facts[p] for p in pr]
    if fin['rule'] == 'POS':
        want = [Ofact(I['a'], I['b'], I['m']), Pfact(I['a'], I['b'], I['k'])]
    elif fin['rule'] == 'DIST':
        if not distinct or V(I['a']) == V(I['b']):
            return False, 'final: DIST not allowed'
        want = [Pfact(I['a'], I['b'], 0)]
    else:
        return False, 'final: unknown rule'
    if prem != want:
        return False, 'final: premises do not match'
    return True, 'ok (%d steps, final %s)' % (len(facts), fin['rule'])


if __name__ == '__main__':
    # usage: proof_check.py proofs.json   (file written by run_all.py)
    data = json.load(open(sys.argv[1]))
    bad = 0
    for rec in data['proofs']:
        ok, msg = check_proof(rec['edges'], rec['distinct'], rec['proof'], rec.get('nsettings'), rec.get('ext', False))
        if not ok:
            bad += 1
            print('FAIL', rec['label'], msg)
    print(json.dumps({'checked': len(data['proofs']), 'failed': bad}))
