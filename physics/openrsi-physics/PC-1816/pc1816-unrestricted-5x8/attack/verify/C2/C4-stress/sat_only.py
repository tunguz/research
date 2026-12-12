#!/usr/bin/env python3
"""C4 stress (verifier): exact SAT decision (CaDiCaL, totalizer encoding) of
'<= 6 conservative projective masks hit every core' for the verifier's
conservative-mask CEGAR cores, for the three orbits where the track's stored
cores were NOT sufficient with conservative masks.  UNSAT = exact
combinatorial confirmation of the CEGAR's 'infeasible' (given the cores,
which check_cons.py certifies independently)."""
import json, os, sys, time, warnings
warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)


def main():
    from common import alice_from
    from evaluator import Config
    from cover import maximal_masks
    from pysat.solvers import Solver
    from pysat.card import CardEnc, EncType
    cons = {tuple(json.loads(l)['idx']): json.loads(l)['cores'] for l in open(os.path.join(HERE, 'results', 'cegar_cons.jsonl'))}
    order = [(0, 10, 11, 13, 18, 21), (1, 4, 11, 14, 16, 19), (0, 10, 11, 12, 16, 19)]
    if os.environ.get("ONLY"):
        order = [tuple(int(t) for t in os.environ["ONLY"].split(","))]
    fn = os.path.join(HERE, 'results', 'sat_only.jsonl')
    for idx in order:
        t = time.time()
        C = Config(alice_from('e57', list(idx)))
        mm = maximal_masks(list(C.candidate_masks(include_free=True)))
        cores = cons[idx]
        clauses = [[j + 1 for j in range(len(mm)) if mm[j] & sum(1 << w for w in c)] for c in cores]
        card = CardEnc.atmost(lits=list(range(1, len(mm) + 1)), bound=6, top_id=len(mm), encoding=EncType.totalizer)
        with Solver(name='cadical195', bootstrap_with=clauses + card.clauses) as s:
            sat = s.solve()
            model = s.get_model() if sat else None
        rec = {'idx': list(idx), 'nmasks': len(mm), 'ncores': len(cores), 'sat_le_6': bool(sat), 'time': time.time() - t}
        if sat:
            rec['chosen'] = [hex(mm[j]) for j in range(len(mm)) if model[j] > 0]
        open(fn, 'a').write(json.dumps(rec) + '\n')
        print(json.dumps(rec), flush=True)


if __name__ == '__main__':
    main()
