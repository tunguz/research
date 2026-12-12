#!/usr/bin/env python3
"""Power-limit sweep with the independent base engine (find_obstruction's rule set):
new exact cores in coincident mode, numerical cores in distinct mode, at L = 8, 10, 12.
Writes results/extra_levels.json."""
import json, os, sys, collections
HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
from mp_engine import Closure
STATE = os.path.normpath(os.path.join(HERE, '../../../state/cegar5x8/results/state.json'))
st = json.load(open(STATE))
out = collections.OrderedDict()
for L in (8, 10, 12):
    ex = [C for C, i in zip(st['cores'], st['core_info']) if i['kind'] == 'exact']
    nu = [C for C, i in zip(st['cores'], st['core_info']) if i['kind'] != 'exact']
    out['L%d' % L] = {'new_exact_coincident': sum(Closure(5, C, L, False).run() is not None for C in ex),
                      'new_exact_distinct': sum(Closure(5, C, L, True).run() is not None for C in ex),
                      'new_numerical_distinct': sum(Closure(5, C, L, True).run() is not None for C in nu)}
    print(L, out['L%d' % L], flush=True)
json.dump(out, open(os.path.join(HERE, 'results', 'extra_levels.json'), 'w'), indent=1)
