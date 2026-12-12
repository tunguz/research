#!/usr/bin/env python3
"""Positive control for the numerical soundness tests: plant deliberately UNSOUND variants of the one-step
rules into c3_check.derive and confirm that c3_derive_soundness detects false conclusions.
  variant 'perp_sign'      : perp concludes PROP(a,d,m-p) instead of PROP(a,d,p-m)
  variant 'transfer_sign'  : transfer concludes REL{x,t}^(q+k) instead of ^(q-k)
  variant 'no_indep'       : perp fires for every vertex pair {b,c}, with no independence witness at all
"""
import sys, os, io, json, contextlib
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import c3_check as C3
import c3_derive_soundness as DS
orig = C3.derive

def make(variant):
    def bad_derive(prem, x, indep_key):
        kinds = [p[0] for p in prem]
        out = set(orig(prem, x, indep_key))
        if variant == 'perp_sign' and kinds == ['R'] * 4:
            out = {('P', c[1], -c[2]) if c[1][0] != c[1][1] else c for c in out}
        if variant == 'transfer_sign' and sorted(kinds) == ['P', 'R']:
            pk = prem[0] if prem[0][0] == 'P' else prem[1]
            rk = prem[1] if prem[0][0] == 'P' else prem[0]
            out = set()
            for (xx, y, k) in C3.prop_orients(pk):
                for (s, t, q) in C3.rel_orients(rk):
                    if s == y:
                        out.add(C3.rel_key(xx, t, q + k))
        if variant == 'no_indep' and kinds == ['R'] * 4:
            # perp WITHOUT any independence witness: try every vertex pair as {b,c}
            verts = sorted({w for p in prem for w in p[1]})
            for i in range(len(verts)):
                for j in range(i + 1, len(verts)):
                    fake = C3.rel_key(verts[i], verts[j], 0)
                    out |= orig(prem, x, fake)
        return out
    return bad_derive

res = {}
for variant in ('perp_sign', 'transfer_sign', 'no_indep'):
    C3.derive = make(variant)
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        DS.main(['--trials', '15', '--seed', '5', '--L', '2'])
    txt = buf.getvalue()
    st = json.loads(txt[:txt.index('}') + 1])
    res[variant] = {'false_conclusions': st['false_conclusions'], 'conclusions_checked': st['conclusions_checked']}
C3.derive = orig
print(json.dumps(res, indent=1))
