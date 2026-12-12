#!/usr/bin/env python3
"""Standalone EXACT replay (standard library only) of the lower bound
fractional POVM cover at G = I  >=  sum(mu') = 43.49913  for the E57 orbit
[10,11,12,14,16,19]: rebuilds the configuration, special lines and masks exactly
(verify_exact_n3.e57_library), reads step13_certs.json (rational weights mu',
word order, separating matrices keyed by generator bitmask) and re-runs the
branch and bound: a child generator set E with a stored matrix is pruned only
after the matrix is checked exactly (tr H < 0, v^dag H v >= 0 on the special
lines of E, H PSD on a^perp for the planes of E); any other child is explored.
Valid iff every explored set has weight <= 1.  Usage: verify_exact_lb.py"""
import itertools, json, os, sys
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import verify_exact_n3 as VX

def main():
    d = json.load(open(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, 'step13_certs.json')))
    rays, bases = VX.e57_library()
    alice = [[rays[i] for i in bases[b]] for b in (10, 11, 12, 14, 16, 19)]
    srays = [alice[x][o] for x in range(6) for o in range(3)]
    words = list(itertools.product(range(3), repeat=6))
    fix = [[sum(1 << i for i, w in enumerate(words) if w[x] == o) for o in range(3)] for x in range(6)]
    lines = []
    for a, b in itertools.combinations(srays, 2):
        c = VX.cross_cj(a, b)
        if not any(VX.parallel(c, l) for l in lines): lines.append(c)
    def hit(v):
        h = 0
        for s, a in enumerate(srays):
            if VX.inner(a, v) == VX.Z0: h |= fix[s // 3][s % 3]
        return h
    masks = [hit(l) for l in lines] + [fix[s // 3][s % 3] for s in range(18)]   # 18 distinct rays: contains(a) = fix
    nl = len(lines)
    mu = {int(k): Fr(v) for k, v in d['mu_scaled'].items()}
    order = d['word_order']
    assert sorted(order) == sorted(mu) and all(m >= 0 for m in mu.values())
    certs = d['certs']
    elig = {}
    for w in order:
        e = 0
        for g, mk in enumerate(masks):
            if (mk >> w) & 1: e |= 1 << g
        elig[w] = e
    checked = {}
    def certified(E):
        if E in checked: return checked[E]
        H = certs.get(hex(E))
        ok = False
        if H is not None:
            H = [[(Fr(z[0]), Fr(z[1])) for z in row] for row in H]
            ok = VX.is_herm(H) and H[0][0][0] + H[1][1][0] + H[2][2][0] < 0
            g = 0
            while ok and g < len(masks):
                if (E >> g) & 1:
                    if g < nl: ok = VX.hform(H, lines[g], lines[g])[0] >= 0
                    else: ok = VX.psd_on_perp(H, srays[g - nl])
                g += 1
        checked[E] = ok
        return ok
    nodes, maxw, pruned = 0, Fr(0), 0
    stack = [(0, Fr(0), (1 << len(masks)) - 1)]
    while stack:
        pos, wT, E = stack.pop(); nodes += 1
        rest = sum((mu[w] for w in order[pos:] if E & elig[w]), Fr(0))
        if wT + rest <= 1: continue
        ch = []
        for q in range(pos, len(order)):
            w = order[q]; E2 = E & elig[w]
            if E2 == 0: continue
            if certified(E2): pruned += 1; continue
            wT2 = wT + mu[w]
            maxw = max(maxw, wT2)
            ch.append((q + 1, wT2, E2))
        stack.extend(reversed(ch))
    lb = sum(mu.values(), Fr(0))
    res = {'n_lines': nl, 'nodes': nodes, 'certs_used_ok': sum(checked.values()), 'max_weight_explored': float(maxw),
           'valid': maxw <= 1, 'exact_lower_bound': str(lb), 'exact_lower_bound_float': float(lb)}
    print(json.dumps(res))

if __name__ == '__main__':
    main()
