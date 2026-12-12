#!/usr/bin/env python3
"""C5 verifier: audit the five B2 state files (main run + four replicates) read-only.

Checks, per run: solver / phase seed as claimed; result UNSAT; no provisional / realizable entries;
one log entry per SAT candidate, each with exactly one attempt ('combinatorial filter on candidate');
core k comes from entry k and is a subset of candidate k; core_info says combinatorial, no distinct
rays; certificate 'source' fields match.  Then, independently of the logs, re-runs B1's
certify_combinatorial(P, candidate, distinct_rays=False) on every one of the candidates and on
every core, and re-checks that each candidate covers its Bob groups (cegar.covers).
usage: audit_states.py OUT_JSON
"""
import json, os, sys, time
B2 = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'exact', 'cegar4x11'))
sys.path.insert(0, B2)
import b2util as U   # noqa: E402  (sets sys.path for nonmax / certify)
import exact_engine as E   # noqa: E402
import cegar as CG   # noqa: E402

RUNS = [('main', 'state_fresh.json', 'certificates', 'cadical195', None, 25),
        ('rep_glucose4_snone', 'runs/rep_glucose4_snone/state.json', 'runs/rep_glucose4_snone/certificates', 'glucose4', None, 30),
        ('rep_cadical195_s1', 'runs/rep_cadical195_s1/state.json', 'runs/rep_cadical195_s1/certificates', 'cadical195', 1, 26),
        ('rep_maplechrono_s2', 'runs/rep_maplechrono_s2/state.json', 'runs/rep_maplechrono_s2/certificates', 'maplechrono', 2, 35),
        ('rep_minisat22_s3', 'runs/rep_minisat22_s3/state.json', 'runs/rep_minisat22_s3/certificates', 'minisat22', 3, 35)]


def main():
    out = {'runs': {}, 'problems': []}
    tot_cand = tot_comb = 0
    for name, sp, cd, solver, seed, ncl in RUNS:
        st = json.load(open(os.path.join(B2, sp)))
        P = st['P']
        r = {'solver': st.get('solver', '(absent)'), 'phase_seed': st.get('phase_seed', '(absent)'),
             'result': st['result'], 'cores': len(st['cores']), 'entries': len(st['log']),
             'provisional': len(st['provisional']), 'realizable': len(st['realizable'])}
        prob = []
        if name != 'main':
            if st.get('solver') != solver or st.get('phase_seed') != seed:
                prob.append(f'solver/seed mismatch {st.get("solver")}/{st.get("phase_seed")}')
        if st['result'] != 'UNSAT':
            prob.append('result not UNSAT')
        if len(st['cores']) != ncl:
            prob.append(f'core count {len(st["cores"])} != claimed {ncl}')
        if st['provisional'] or st['realizable']:
            prob.append('provisional/realizable entries present')
        if len(st['log']) != len(st['cores']):
            prob.append('entries != cores')
        t0 = time.time()
        ncomb_cand = ncomb_core = 0
        sizes = []
        for k, e in enumerate(st['log']):
            att = e['attempts']
            if not (len(att) == 1 and att[0][0] == 'combinatorial filter on candidate'):
                prob.append(f'entry {k}: attempts {att}')
            if e.get('result') != f'exact core {k}':
                prob.append(f'entry {k}: result {e.get("result")}')
            if 'checker_failure' in e:
                prob.append(f'entry {k}: checker failure')
            S = U.edges_from_json(e['candidate'])
            C = U.edges_from_json(st['cores'][k])
            if not set(C) <= set(S):
                prob.append(f'entry {k}: core not subset of candidate')
            if att and att[0][1] != len(C):
                prob.append(f'entry {k}: attempt size {att[0][1]} != core size {len(C)}')
            if not CG.covers(S, [[tuple(q) for q in g] for g in e['groups']], P):
                prob.append(f'entry {k}: candidate does not cover its groups')
            ci = st['core_info'][k]
            if ci['method'] != 'combinatorial' or ci['distinct_rays'] or ci['how'] != 'combinatorial deletion filter on the candidate' or ci['iteration'] != k:
                prob.append(f'entry {k}: core_info {ci}')
            cert = json.load(open(os.path.join(B2, cd, ci['cert_file'])))
            src = cert.get('source', {})
            if src.get('core_index') != k or src.get('iteration') != k or src.get('tag') != st['tag']:
                prob.append(f'entry {k}: cert source {src}')
            if cert['assumptions'].get('distinct_rays') or cert['method'] != 'combinatorial':
                prob.append(f'entry {k}: cert assumptions {cert["assumptions"]}')
            c1, _ = E.certify_combinatorial(P, S, False)
            c2, _ = E.certify_combinatorial(P, C, False)
            ncomb_cand += c1 is not None
            ncomb_core += c2 is not None
            if c1 is None:
                prob.append(f'entry {k}: candidate NOT refuted by certify_combinatorial')
            if c2 is None:
                prob.append(f'entry {k}: core NOT refuted by certify_combinatorial')
            sizes.append((len(S), len(C), len(e['groups'])))
        r.update({'candidates_refuted_by_comb_recheck': ncomb_cand, 'cores_refuted_by_comb_recheck': ncomb_core,
                  'sizes_candidate_core_groups': sizes, 'seconds': round(time.time() - t0, 1), 'problems': prob})
        out['runs'][name] = r
        out['problems'] += [f'{name}: {p}' for p in prob]
        tot_cand += len(st['log'])
        tot_comb += ncomb_cand
        print(name, json.dumps({k: v for k, v in r.items() if k != 'sizes_candidate_core_groups'}), flush=True)
    out['total_candidates'] = tot_cand
    out['total_candidates_refuted'] = tot_comb
    out['replicate_cores'] = sum(out['runs'][n]['cores'] for n in out['runs'] if n != 'main')
    json.dump(out, open(sys.argv[1], 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'runs'}))


if __name__ == '__main__':
    main()
