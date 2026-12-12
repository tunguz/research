#!/usr/bin/env python3
"""C4 stress (verifier): independent validation of the cores learned by the
verifier's CONSERVATIVE-mask CEGAR rerun (results/cegar_cons.jsonl):
  * own dual certificate (check_stored.dual_cert) for every core,
  * exact SAT (CaDiCaL): can <= 6 conservative projective masks hit every
    certified core?  UNSAT = exact combinatorial proof that no 6 projective
    bases + 1 POVM exclude all words (given the certified cores and the
    completeness of the conservative mask family),
  * own dual certificate for every stored survivor set S of the track's 8
    partial covers (S not excludable by one POVM)."""
import json, os, sys, time, warnings
warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)
from check_stored import own_generators, eligible, dual_cert


def main():
    from common import alice_from, popcount
    from evaluator import Config
    from cover import maximal_masks
    from pysat.solvers import Solver
    from pysat.card import CardEnc, EncType
    stored = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(os.path.join(SURV, 'results', 'completion_e57_six.jsonl'))}
    out = []
    for l in open(os.path.join(HERE, 'results', 'cegar_cons.jsonl')):
        r = json.loads(l)
        idx = r['idx']; t0 = time.time()
        alice = alice_from('e57', idx)
        C = Config(alice)
        nb = len(C.words)
        ms = C.candidate_masks(include_free=True)
        mm = maximal_masks(list(ms))
        rays, slots, lines, distinct, orth, par = own_generators(alice)
        res = {'idx': idx, 'nmask': len(mm)}
        cores = r['cores']
        certs = [dual_cert(lines, distinct, *eligible([C.words[w] for w in c], slots, orth, par)) for c in cores]
        ok = [d is not None and d['trace_shifted'] < -1e-6 for d in certs]
        res['cores_total'] = len(cores); res['cores_certified'] = int(sum(ok))
        res['cert_worst_trace'] = max(d['trace_shifted'] for d in certs if d is not None)
        res['cert_max_viol'] = max(d['viol'] for d in certs if d is not None)
        good = [c for c, o in zip(cores, ok) if o]
        clauses = [[j + 1 for j in range(len(mm)) if mm[j] & sum(1 << w for w in c)] for c in good]
        card = CardEnc.atmost(lits=list(range(1, len(mm) + 1)), bound=6, top_id=len(mm), encoding=EncType.seqcounter)
        ts = time.time()
        with Solver(name='cadical195', bootstrap_with=clauses + card.clauses) as s:
            sat = s.solve()
        res['sat_le_6_cons_masks_cons_cores'] = bool(sat); res['sat_time'] = time.time() - ts
        # stored survivor sets of the track's partial covers
        st = stored[tuple(idx)]
        sc = []
        for p in st['partial']:
            d = dual_cert(lines, distinct, *eligible([C.words[w] for w in p['S']], slots, orth, par))
            sc.append(None if d is None else d['trace_shifted'])
        res['stored_S_cert_traces'] = sc
        res['stored_S_all_certified'] = all(x is not None and x < -1e-6 for x in sc)
        res['time'] = time.time() - t0
        out.append(res)
        print(json.dumps(res), flush=True)
        json.dump(out, open(os.path.join(HERE, 'results', 'check_cons.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
