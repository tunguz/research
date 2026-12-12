#!/usr/bin/env python3
"""C4 stress (verifier): own float-verified dual certificates for every core
of the verifier's conservative CEGAR rerun (results/cegar_cons.jsonl) and for
every stored survivor set S of the track's partial covers (Cabello-type)."""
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
    stored = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(os.path.join(SURV, 'results', 'completion_e57_six.jsonl'))}
    out = []
    for l in open(os.path.join(HERE, 'results', 'cegar_cons.jsonl')):
        r = json.loads(l)
        alice = alice_from('e57', r['idx'])
        C = Config(alice)
        rays, slots, lines, distinct, orth, par = own_generators(alice)
        certs = [dual_cert(lines, distinct, *eligible([C.words[w] for w in c], slots, orth, par)) for c in r['cores']]
        tr = [None if d is None else d['trace_shifted'] for d in certs]
        sS = [dual_cert(lines, distinct, *eligible([C.words[w] for w in p['S']], slots, orth, par)) for p in stored[tuple(r['idx'])]['partial']]
        rec = {'idx': r['idx'], 'cons_cores': len(tr), 'cons_cores_certified': sum(1 for x in tr if x is not None and x < -1e-6),
               'worst_trace': max(x for x in tr if x is not None), 'max_viol': max(d['viol'] for d in certs if d is not None),
               'stored_S_certified': sum(1 for d in sS if d is not None and d['trace_shifted'] < -1e-6), 'stored_S_total': len(sS),
               'stored_S_worst_trace': max(d['trace_shifted'] for d in sS if d is not None)}
        out.append(rec)
        print(json.dumps(rec), flush=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'cert_only.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
