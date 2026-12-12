#!/usr/bin/env python3
"""Follow-up to mutate_check.py: the 200<->201 label swap was accepted. Check
whether that is a checker gap or a genuinely valid certificate (each POVM also
excludes the other word), and run a swap 0<->728 that should be rejected."""
import copy, io, json, os, sys, contextlib
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import check_W_exact as C
from fractions import Fraction as Fr
SRC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
W0 = json.load(open(SRC + '/cert_W.json')); M0 = json.load(open(SRC + '/cert_member.json'))
cb = [[C.vec_from_exps(v) for v in B] for B in W0['bases']]
def excludes(terms, w):
    for vv, c in terms:
        v = [(Fr(p), Fr(q)) for p, q in vv]
        if not any(C.iszero(C.herm_ip(cb[k][w[k]], v)) for k in range(6)):
            return False
    return True
out = {}
for i, j in ((200, 201), (0, 728)):
    wi, wj = M0['words'][i]['word'], M0['words'][j]['word']
    out['%d<->%d' % (i, j)] = {'words': [wi, wj],
        'povm_i_excludes_word_j': excludes(M0['words'][i]['terms'], wj),
        'povm_j_excludes_word_i': excludes(M0['words'][j]['terms'], wi)}
    M = copy.deepcopy(M0); M['words'][i]['word'] = wj; M['words'][j]['word'] = wi
    d = os.path.join(HERE, 'mut', 'swap_%d_%d' % (i, j)); os.makedirs(d, exist_ok=True)
    json.dump(W0, open(d + '/cert_W.json', 'w')); json.dump(M, open(d + '/cert_member.json', 'w'))
    with contextlib.redirect_stdout(io.StringIO()):
        r = C.main(d)
    out['%d<->%d' % (i, j)]['checker_accepts_swapped'] = r['claim_W_equals_I3_exact']
print(json.dumps(out, indent=1))
json.dump(out, open(os.path.join(HERE, 'mutate_extra.json'), 'w'), indent=1)
