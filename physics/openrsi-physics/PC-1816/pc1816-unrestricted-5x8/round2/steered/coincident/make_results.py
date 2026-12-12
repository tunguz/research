#!/usr/bin/env python3
"""Assemble results.json for track M2 from the run states, proofs and logs in this folder."""
import json
import os
import re
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))


def J(p):
    p = os.path.join(HERE, p)
    return json.load(open(p)) if os.path.exists(p) else None


def T(p):
    p = os.path.join(HERE, p)
    return open(p).read() if os.path.exists(p) else ''


def drup(p):
    t = T(p)
    m = re.search(r'(\d+) lemmas read.*?(\d+) failures.*?conflict reached at lemma (\d+); ([\d.]+) s', t, re.S)
    return {'log': p, 'verified': 's VERIFIED' in t, 'lemmas': int(m.group(1)) if m else None,
            'failures': int(m.group(2)) if m else None, 'conflict_at': int(m.group(3)) if m else None,
            'seconds': float(m.group(4)) if m else None}


def run_summary(state):
    s = J(state)
    if s is None:
        return None
    ci = s.get('core_info', [])
    out = {'state': state, 'result': s.get('result'), 'cores': len(s.get('cores', [])), 'open_provisional': len(s.get('open', [])),
           'iterations': len(s.get('log', [])), 'core_settings': dict(Counter(c['settings'] for c in ci)),
           'core_C_premises': dict(Counter(c['C'] for c in ci)), 'core_N_premises': dict(Counter(c['N'] for c in ci)),
           'contradictions': dict(Counter(c['contradiction'] for c in ci)),
           'candidates_with_coincidence': sum(1 for e in s.get('log', []) if e.get('Cfull', 0) > 0),
           'elapsed_s': s.get('elapsed'), 'found': s.get('found', [])}
    if 'stats' in s:
        out['stats'] = s['stats']
    nums = [o.get('numerics') for o in s.get('open', []) if o.get('numerics')]
    if nums:
        out['open_numerics'] = {'tested': len(nums), 'realizable': sum(1 for n in nums if n['realizable']),
                                'min_residual2': min(n['residual2'] for n in nums),
                                'starts_each': sorted({n['starts'] for n in nums})}
    return out


def main():
    res = {
        'track': 'M2 (round 2): steered-basis model with coincident rays',
        'folder': HERE,
        'model': {
            'definition': (
                'Alice: P rank-one projective measurements; steered vectors X_{x,i} form a K-orthonormal basis per setting '
                '(K = G^{-1} positive definite; Schmidt rank 3 is automatic by condition (i)). Rays of DIFFERENT settings may '
                'coincide (any pattern, duplicate settings included). Variables for each cross-setting vertex pair: e(u,v) = '
                '[u^*v = 0], c(u,v) = [u ~ v]. Bob: B settings of steered-basis types T1(u) = {u^, basis of u^perp}, T2(u,v) = '
                '{u^, v^, (u x v)^*} (e(u,v)), T3(u,v,w) = {u^, v^, w^} for ANY three vertices whose classes are pairwise '
                'recorded-orthogonal. Credited zeros: class-level recorded orthogonality (some members in different settings '
                'with e = 1) for ray outcomes; class(u) for the perp vectors of T1(u); class(u), class(v) for the perp of T2(u,v). '
                'A word is excluded iff every outcome has a credited zero with a ray of the word. With all c = 0 this is exactly '
                'the archived model nonmax/graph_sat.py (tri_extra=True).'),
            'not_covered': ['Bob vectors on special lines (Cabello mechanism) and general Bob POVMs',
                            'same-setting orthogonality between two rays that coincide with no ray of another setting',
                            'incidental extra zeros of perp vectors', 'Alice POVMs'],
            'rules': {
                'R2 (survives unchanged)': 'at most two neighbours of u in any other setting: three vectors of one setting span C^3.',
                "R1' (replaces C4-free)": ('4-cycle a-b-c-d (consecutive vertices in different settings, all relations e) implies '
                                           'c(a,c) or c(b,d); same-setting disjuncts are dropped. Proof: if b, d are independent, '
                                           'span{b,d}^perp is a line containing a and c; else b ~ d. Two vertices of one setting are '
                                           'K-orthogonal, hence never proportional.'),
                "R3' (replaces no-hexagon)": ('a hexagon between settings x, y with permutation pi implies c(x_i, y_pi(i)) for all i. '
                                              'Proof: pole rule x_i ~ K y_pi(i); K-orthogonality of x gives y_pi(i)^* K^3 y_pi(i\') = 0, '
                                              'so K^2 is diagonal in the orthonormal basis K^{1/2} y_j; these are eigenvectors of K^2, '
                                              'hence of K (K > 0); so y is an eigenbasis of K and x_i ~ K y_pi(i) ~ y_pi(i).'),
                'Q1': 'c(u,v) => not e(u,v)  (proportional nonzero vectors are not orthogonal)',
                'Q2': 'u coincides with at most one vertex of each other setting (vertices of one setting are not proportional)',
                'Q3': 'c is transitive (across three settings)',
                'Q4': 'c(u,v) => (e(u,w) <=> e(v,w)) for w in a third setting',
                'Q5': 'two coincidences between settings x, y force the third (K-orthogonal complement of the same plane)',
                'Q6 (optional, valid, not used in the proofs)': 'crossed consistency c(u,v), c(w2,w), u,w2 in x, v,w in y => e(u,w) <=> e(v,w2)'},
            'encoding': ('cmodel.build: served-ness propagates along coincidences (a Bob basis anchored at a shared ray serves '
                         'every setting containing it); same-setting orthogonality induced by a coincidence, s(q,n), is an OR of '
                         'witnesses c(q,r) & e(r,n) or c(n,r) & e(q,r); T3 ranges over all C(3P,3) anchor triples.'),
        },
        'results': {},
        'tests': {},
    }
    r = res['results']
    r['P4B11_routeA_B2cores'] = {'proof': J('proof/P4B11_coinc_B2.json'), 'drat': drup('logs/drup_P4B11_coinc_B2.log'),
                                  'independent_rup_checker': T('logs/myrup_P4B11_coinc_B2.log').strip(),
                                  'cnf_audit': J('logs/cnf_audit_P4B11_coinc_B2.json'), 'lex_audit': J('logs/audit_P4B11.json'),
                                  'label': 'exact (DRAT-checked) within the coincident-ray model'}
    r['P4B11_routeB_fresh'] = {'loop': run_summary('runs/P4B11_fresh.json'), 'proof': J('proof/P4B11_coinc_fresh.json'),
                                'drat': drup('logs/drup_P4B11_coinc_fresh.log'),
                                'independent_rup_checker': T('logs/myrup_P4B11_coinc_fresh.log').strip(),
                                'cnf_audit': J('logs/cnf_audit_P4B11_coinc_fresh.json'),
                                'label': 'exact (DRAT-checked) within the coincident-ray model'}
    r['P3_anyB'] = {'loop_B14': run_summary('runs/P3B14.json'), 'loop_B200': run_summary('runs/P3B200.json'),
                    'proof': J('proof/P3B200_coinc.json'), 'drat': drup('logs/drup_P3B200_coinc.log'),
                    'label': 'exact within the coincident-ray model (B = 200 makes the cardinality bound vacuous)'}
    r['P5B8_branch_at_least_one_coincidence'] = {'segment1': run_summary('runs/P5B8_branchC_seg1.json'),
                                                 'final': run_summary('runs/P5B8_branchC_final.json'),
                                                 'certificate_check': T('logs/check_branch_certs.log').strip().splitlines()[-1:],
                                                 'label': 'negative-search / partial: loop did not converge'}
    lib = J('lib/P5.json') or {}
    r['library_P5'] = {'summary': lib.get('summary'), 'certificates': 'lib/P5_certs_v2 (re-checked: logs/check_lib_P5_v2.log)',
                       'check': T('logs/check_lib_P5_v2.log').strip().splitlines()[-1:] ,
                       'label': 'exact (each certificate re-checked by check_coinc.py)'}
    rows = ((J('logs/open_attack_first5.json') or {}).get('rows', []) + (J('logs/open_attack_rest.json') or {}).get('rows', []))
    r['open_candidates_probe'] = {
        'snapshot': 'runs/P5B8_branchC_snapshot_for_open_attack.json',
        'attempted': len(rows), 'exact_algebraic': sum(1 for x in rows if x.get('exact')),
        'exact_degrees': dict(Counter(x['exact']['degree'] for x in rows if x.get('exact'))),
        'exact_cores_with_coincidence': sum(1 for x in rows if x.get('exact') and x['exact']['core']['C']),
        'numerically_realizable': sum(1 for x in rows if x['numerics']['realizable']),
        'min_residual2': min((x['numerics']['residual2'] for x in rows), default=None),
        'certificates': 'certs/open_attack/', 'label': 'exact for the certified ones (check_coinc.py + B1 algebraic checker); numerical otherwise'}
    r['uncertified_candidates_smax_probe'] = {'data': J('logs/smax_probe.json'),
        'label': 'numerical: residual^2 of numerical cores falls as the conditioning bound grows (degenerate-limit signature)'}
    r['P4B11_routeA_B2cores']['cross_solvers'] = [J('logs/cross_P4B11_coinc_B2_glucose4.json'), J('logs/cross_P4B11_coinc_B2_minisat22.json')]
    def lastjson(p):
        t = T(p).strip().splitlines()
        try:
            return json.loads(t[-1]) if t else None
        except Exception:
            return None
    res['tests'] = {'rules_P4': J('logs/rules_test_P4.json'), 'rules_P5': J('logs/rules_test_P5.json'),
                    'encoding_vs_semantics_P4': {k: v for k, v in (J('logs/enc_test_P4.json') or {}).items() if k != 'fail_examples'},
                    'encoding_vs_semantics_P5': {k: v for k, v in (J('logs/enc_test_P5.json') or {}).items() if k != 'fail_examples'},
                    'checker_mutations': lastjson('logs/mutation_test.json'),
                    'checker_mutations_branch_certs': lastjson('logs/mutation_test_branch.json'),
                    'lex_audit_routeB': J('logs/audit_P4B11_fresh.json'), 'lex_audit_P3': J('logs/audit_P3B200.json'),
                    'cnf_audit_P3': J('logs/cnf_audit_P3B200.json'),
                    'all_c_zero_equals_graph_sat_P4': J('logs/equiv_c0_P4.json'),
                    'all_c_zero_equals_graph_sat_P5': J('logs/equiv_c0_P5.json'),
                    'checker_branch_certs': T('logs/check_branch_certs.log').strip().splitlines()[-1:],
                    'checker_open_attack_certs': T('logs/check_open_attack_certs.log').strip().splitlines()[-1:]}
    res['replay_log'] = T('logs/verify_all.log').strip().splitlines()
    res['branch_decomposition_5x8'] = (
        'The coincident-ray 5x8 formula F (base + full orbits of all cores) is relabelling-invariant. Every solution has '
        'either all c = 0 (then it is a solution of the distinct-ray model nonmax/graph_sat.py, the subject of track M1) or '
        'some c(u,v) = 1; relabelling maps u -> (0,0), v -> (1,0). F & c((0,0),(1,0)) is invariant under the stabilizer H of '
        'that pair, so lex-leader clauses for generators of H are sound; lazily added core images give a sub-formula, so '
        'UNSAT of the lazy formula would imply UNSAT of F & (OR c). Hence: extended 5x8 UNSAT <=> distinct-ray 5x8 UNSAT and '
        'branch UNSAT. The branch was NOT closed here.')
    res['resources'] = {'cpu_cap': 2, 'wall_time': 'about 2h15m of the 3.5h cap',
                        'cap_note': ('twice, for a few minutes each (around 06:00 and 06:06-06:10), a short numerical test '
                                     'ran as a third process next to the DRAT checker and the 5x8 loop; otherwise at most 2 '
                                     'processes')}
    import hashlib
    res['sha256'] = {}
    for f in sorted(os.listdir(os.path.join(HERE, 'proof'))):
        h = hashlib.sha256(open(os.path.join(HERE, 'proof', f), 'rb').read()).hexdigest()
        res['sha256']['proof/' + f] = h
    res['drup_check_source_sha256'] = '81c54a7bb7874c018766f0961d0c62b082d452ef15847e55505abd515e893e31 (attack/exact/cegar4x11/drup_check.c)'
    res['independent_rup_checker'] = 'myrup_indep compiled from attack/verify/B2/C1-independent/myrup.c (round-one skeptic code)'
    json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
    print('results.json written')


if __name__ == '__main__':
    main()
