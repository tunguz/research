#!/usr/bin/env python3
"""When the slackness test leaves splits of the dual support (swap_supersets.py, 'exact_covers_of_support' > 0),
try to extend each split to a cover of ALL words by the same number of POVMs: every remaining word must join one
column while the generators shared by that column's words still resolve G = I.
Usage: swap_extend.py I,J,K,... [SPLITS]     e.g. swap_extend.py 1,2,3,4,5,6,7,8,9,17      SPLITS = 0,2 restricts
Prints, per split, the number of words that no column can take (any such word kills the split), or the result of a
depth-first assignment (capped at 240 s).   NUMERICAL."""
import common
import pickle
import os
import sys
import time

import core
import povm_check
import slack
from evaluator import Config

idx = [int(x) for x in sys.argv[1].split(',')]
only = [int(x) for x in sys.argv[2].split(',')] if len(sys.argv) > 2 else None
alice = core.alice_from('e57', idx)
C = Config(alice)
nb = len(C.words)
tstar, conv, cols = povm_check.column_generation(alice, verbose=False, max_iter=80, node_limit=400000, return_cols=True)
_, mu = povm_check.lp_dual(cols, nb)
supp = slack.dual_support(mu)
K = int(round(tstar))
print('bases', idx, 'fractional cover', tstar, 'converged', conv, 'dual support', len(supp), flush=True)
cone = povm_check.Cone(C)
NG = len(cone.masks)
tight, _top = slack.tight_sets(cone, mu, supp)
parts = slack.splits(supp, tight, K)
print('tight sets', len(tight), 'splits into %d:' % K, len(parts), flush=True)


def closure(E):
    clo = (1 << nb) - 1
    for g in range(NG):
        if (E >> g) & 1:
            clo &= cone.masks[g]
    return clo


def elig(w):
    return sum(1 << g for g in range(NG) if (cone.masks[g] >> w) & 1)


best = None
undecided = False
for pi, part in enumerate(parts):
    if only is not None and pi not in only:
        continue
    Es = [tight[i][1] for i in part]
    clos = [closure(E) for E in Es]
    un = C.ALL
    for c in clos:
        un &= ~c
    U = [i for i in range(nb) if (un >> i) & 1]
    print('split %d: tight sets %s; column sizes with all shared generators %s; words still uncovered %d of %d'
          % (pi, [sorted(tight[i][0]) for i in part], [common.popcount(c) for c in clos], len(U), nb), flush=True)
    eU = {w: elig(w) for w in U}
    opts = {w: [j for j in range(len(Es)) if (Es[j] & eU[w]) and cone.feasible(Es[j] & eU[w])] for w in U}
    dead = [w for w in U if not opts[w]]
    print('   words that no column of this split can take: %d' % len(dead), flush=True)
    if dead:
        print('   example:', C.words[dead[0]], flush=True)
        continue
    order = sorted(U, key=lambda w: len(opts[w]))
    sys.setrecursionlimit(100000)
    t0, nodes, found = time.time(), [0], [None]

    def assign(pos, Ecur):
        nodes[0] += 1
        if found[0] is not None or time.time() - t0 > 240:
            return
        while pos < len(order) and any((Ecur[j] & ~eU[order[pos]]) == 0 for j in range(len(Ecur))):
            pos += 1
        if pos == len(order):
            found[0] = list(Ecur)
            return
        w = order[pos]
        for j in opts[w]:
            E2 = Ecur[j] & eU[w]
            if E2 and cone.feasible(E2):
                En = list(Ecur)
                En[j] = E2
                assign(pos + 1, En)
                if found[0] is not None:
                    return

    assign(0, list(Es))
    timed_out = found[0] is None and time.time() - t0 > 240
    undecided = undecided or timed_out
    print('   assignment search: %d nodes, %.0f s, cover found: %s%s'
          % (nodes[0], time.time() - t0, found[0] is not None, ' (TIMED OUT: this split is undecided)' if timed_out else ''), flush=True)
    if found[0] is not None:
        best = found[0]
        pickle.dump({'idx': idx, 'E': best, 'nl': cone.nl}, open(os.path.join(common.RES, 'swap_extend_found_%s.pkl' % '-'.join(map(str, idx))), 'wb'))
        break
if best:
    print('RESULT: CANDIDATE %d-SETTING COVER FOUND (verify exactly before reporting)' % K)
elif undecided:
    print('RESULT: undecided (an assignment search timed out)')
else:
    print('RESULT: no %d-setting cover from these splits' % K)
