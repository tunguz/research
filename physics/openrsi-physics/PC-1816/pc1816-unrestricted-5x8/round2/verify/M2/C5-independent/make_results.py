#!/usr/bin/env python3
"""Assemble results.json for verifier C5 (track M2: encoding / c=0 / checker cross-checks)."""
import glob
import json
import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))


def load(fn):
    p = os.path.join(HERE, fn)
    if not os.path.exists(p):
        return None
    d = json.load(open(p))
    if isinstance(d, dict):
        for k in ('examples', 'geo_rule_violation_examples', 'suspicious_examples'):
            if k in d:
                d[k + '_count'] = len(d[k])
                del d[k]
    return d


def lastjson(fn):
    p = os.path.join(HERE, fn)
    if not os.path.exists(p):
        return None
    out = []
    for line in open(p):
        line = line.strip()
        if line.startswith('{'):
            try:
                out.append(json.loads(line))
            except Exception:  # noqa: BLE001
                pass
    return out


res = {
    'claim': 'C5 (track M2): CNF vs class-level semantics complete & sound on rules(+Q6)-consistent assignments; '
             'all c = 0 agrees with nonmax/graph_sat.py; check_coinc.py rejects targeted corruptions',
    'reproduction_of_track_commands': {
        'log': 'repro_track.log',
        'outputs': lastjson('repro_track.log'),
        'P5_log': 'repro_track_P5.log',
        'P5_outputs': lastjson('repro_track_P5.log'),
        'label': 'reproduced exactly: P4 enc_test seed 21, equiv_c0 seed 4, mutation_test seed 3 give the archived '
                 'numbers; P5 enc_test seed 22 and equiv_c0 seed 5 give the archived P5 numbers (seeds 23 / 4 also pass); '
                 'mutation_test on the current 1093 branch certificates: 400/400 rejected',
    },
    'independent_encoding_vs_my_semantics': {
        'method': 'indep_enc.py: own semantics from the model definition; per configuration EXHAUSTIVE over all '
                  'C(3P,3)+cross+3P single Bob groups (validity) and all 3^P words (complete & sound), plus random '
                  'multi-group sets; sources: exact integer / Gaussian-integer realizations (geo), rules+Q6 SAT samples '
                  '(sat), forced T3 + disjoint excluded word (tri)',
        'P3_geo_sat_tri': load('indep_enc_P3_tri.json'),
        'P4_geo_sat': load('indep_enc_P4.json'),
        'P5_geo_sat': load('indep_enc_P5.json'),
        'P4_geo_sat_tri': load('indep_enc_P4_tri.json'),
        'P5_geo_sat_tri': load('indep_enc_P5_tri.json'),
        'negative_controls': {os.path.basename(f): load(os.path.basename(f))
                              for f in sorted(glob.glob(os.path.join(HERE, 'negctl_*.json')))},
        'label': 'numerical-free exact SAT evaluation on sampled configurations (sampling, not exhaustive over configurations)',
    },
    'my_semantics_vs_cmodel_Config': {'P4': load('sem_vs_config_P4.json'), 'P5': load('sem_vs_config_P5.json')},
    'q6_necessity_probe': {
        'file': 'noq6_probe_P4.json',
        'result': load('noq6_probe_P4.json'),
        'meaning': 'on assignments that satisfy the proof CNF rule clauses (R1..Q5) but violate Q6 the CNF is NOT complete '
                   'w.r.t. the class semantics (soundness still holds); harmless for the UNSAT proofs because Q6 holds in '
                   'every geometric configuration and the claim restricts to rules+Q6-consistent assignments',
    },
    'derivation': [
        'Classes: Q3 + Q2 make every c-class a clique with at most one vertex per setting.',
        'Cross-setting n, n2: class-level recorded orthogonality <=> e(n, n2) (Q4 applied twice; the crossed case where a '
        'class-mate of n and a class-mate of n2 share settings with n2 and n is exactly Q6; Q1 excludes self-orthogonal classes).',
        'Same-setting q, n: class-level recorded orthogonality <=> some witness c(q,r)&e(r,n) or c(n,r)&e(q,r) (Q4).',
        'Exclusions: T1(u)/T2(u,v)/T3 exclude w iff (cw route) a vertex of w in an anchor class has an e-partner in w, '
        'or (T3 only, dw route) w avoids all anchor classes and every anchor has a recorded partner in w (own-setting '
        'partners through the s witnesses). These are exactly the CNF routes cw (served propagates along c by zz) and dw.',
        'Hence on every assignment satisfying Q1-Q4 and Q6 the card-free CNF with fixed (e, c, groups) admits exactly the '
        'semantically covered words, and group validity coincides: complete and sound in general, not only on samples.',
        'With c = 0: s and zz are forced false, same-setting g3 are forced off, R1/R3 lose their c-disjuncts, and the word '
        'clauses reduce literally to graph_sat.py (tri_extra=True).',
    ],
    'notes': [
        'equiv_c0.py: [g for g in groups if g != rng.choice(groups)] redraws the random choice for every element, so it '
        'removes a random subset (possibly none, possibly several) rather than exactly one group; the agreement test '
        'remains valid.',
        'check_coinc.py is stricter than necessary on format (fixed premise order, perp pair orientation and redundant j, '
        'eigen only to power 1, orientation of transfer conclusions); this costs completeness of the checker, not soundness.',
        'check_coinc.py without --cores accepts certificates whose premise lists were enlarged (stronger, still valid '
        'statements); binding a certificate to the saved core requires --cores.',
        'The geo/sat sources rarely exercise the disjoint-T3 (dw) route; the forced source (tri) does (see '
        'dw_route_exclusions); the track sampler itself exercises it modestly (track_enc_dw_coverage.json).',
    ],
    'track_sampler_path_coverage': load('track_enc_dw_coverage.json'),
    'c0_equivalence': {
        'method': 'indep_c0.py: exact syntactic equality of the e-only rule clauses after c = 0; per sampled E '
                  '(graph_sat rule models with forced triangles + exact distinct-ray realizations) exhaustive over '
                  'single groups: validity and covered-word sets of graph_sat, cmodel(coinc=False), '
                  'cmodel(coinc=True)+c=0 and my semantics must coincide; random multi-group sets',
        'P4_B11': load('indep_c0_P4.json'),
        'P5_B8': load('indep_c0_P5.json'),
        'P5_B8_seed52': load('indep_c0_P5_seed52.json'),
        'negative_control_graph_sat_without_tri_extra': load('negctl_c0_no_tri_extra.json'),
    },
    'checker_mutations': {
        'method': 'indep_mut.py: own mutation kinds + own independent checker (my_check) as referee',
        'track_dirs_P4B11_fresh_libP5_P3B200': load('indep_mut_main.json'),
        'branch_certs_P5B8_branchC': load('indep_mut_branch.json'),
    },
}
enc = [v for k, v in res['independent_encoding_vs_my_semantics'].items() if k.startswith('P') and v]
tot = {}
for d in enc:
    for k in ('validity_checks', 'validity_mismatch', 'group_tests', 'complete_fail', 'sound_fail', 'multi_tests',
              'multi_fail', 'geo_rule_violations', 'configs_geo', 'configs_sat', 'configs_tri',
              'dw_route_exclusions', 'dw_route_needing_same_setting'):
        tot[k] = tot.get(k, 0) + (d.get(k) or 0)
tot['configs'] = tot['configs_geo'] + tot['configs_sat'] + tot['configs_tri']
c0 = [v for k, v in res['c0_equivalence'].items() if k.startswith('P') and v]
mut = [v for v in res['checker_mutations'].values() if isinstance(v, dict)]
res['summary'] = {
    'encoding_totals': tot,
    'c0_totals': {'samples': sum(d.get('samples', 0) for d in c0),
                  'group_checks': sum(d.get('groups_checked', 0) for d in c0),
                  'validity_disagree': sum(d.get('validity_disagree', 0) for d in c0),
                  'coverage_disagree': sum(d.get('coverage_disagree', 0) for d in c0),
                  'multi_disagree': sum(d.get('multi_disagree', 0) for d in c0),
                  'rules_equal_all': all(d.get('rules_equal') for d in c0)},
    'mutation_totals': {'mutations': sum(d['mutations'] for d in mut),
                        'ck_accepted_but_my_checker_rejected': sum(d['ck_accepted_but_my_checker_rejected'] for d in mut),
                        'originals_ck_ok': sum(d['originals']['ck_ok'] for d in mut),
                        'originals_my_ok': sum(d['originals']['my_ok'] for d in mut),
                        'originals_total': sum(d['originals']['total'] for d in mut)},
    'verdict': 'claim C5 confirmed (not refuted, not overstated): exact SAT evaluation on sampled configurations '
               '(no mismatch), plus a general derivation of completeness/soundness under Q1-Q4 and Q6; Q6 is necessary '
               '(probe) and valid for every geometric configuration',
    'labels': {'encoding / c0 / mutation tests': 'exact evaluation on samples (not exhaustive over configurations)',
               'derivation': 'exact (proof sketch, results.json derivation)',
               'reproduction': 'exact reproduction of the track numbers'},
}
json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
print('written results.json')
