#!/usr/bin/env python3
"""C4 stress (verifier): independent float-verified dual certificates for the
'unexcludable words' (single-word cores) of the 11 non-Cabello orbits in the
track's completion_e57_six.jsonl, plus the check that no conservative
projective mask contains them (a projective basis is a POVM)."""
import json, os, sys, warnings
warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)
from check_stored import own_generators, eligible, dual_cert


def main():
    from common import alice_from
    from evaluator import Config
    out = []
    for l in open(os.path.join(SURV, 'results', 'completion_e57_six.jsonl')):
        r = json.loads(l)
        if r.get('min_real') == 9:
            continue
        alice = alice_from('e57', r['idx'])
        C = Config(alice)
        ms = C.candidate_masks(include_free=True)
        rays, slots, lines, distinct, orth, par = own_generators(alice)
        words = [c[0] for c in r['cores'] if len(c) == 1]
        tr = []
        for w in words:
            d = dual_cert(lines, distinct, *eligible([C.words[w]], slots, orth, par))
            tr.append(None if d is None else d['trace_shifted'])
        in_proj = sum(1 for w in words if any((m >> w) & 1 for m, kv in ms.items() if kv[0] != 'v'))
        in_free = sum(1 for w in words if any((m >> w) & 1 for m, kv in ms.items() if kv[0] == 'v'))
        rec = {'idx': r['idx'], 'n_unexcludable_words': len(words),
               'certified': sum(1 for x in tr if x is not None and x < -1e-6),
               'worst_trace': max(x for x in tr if x is not None) if any(x is not None for x in tr) else None,
               'words_in_some_nonfree_projective_mask (must be 0)': in_proj,
               'words_in_some_free_triple_mask (unrealizable if dead)': in_free}
        out.append(rec)
        print(json.dumps(rec), flush=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'check_dead11.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
