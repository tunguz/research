#!/usr/bin/env python3
"""Collect the C5 verification outputs into results.json (this folder)."""
import glob
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def J(name):
    p = os.path.join(HERE, name)
    if not os.path.exists(p):
        return None
    try:
        d = json.load(open(p))
    except Exception:
        return None
    if isinstance(d, dict):
        d = {k: v for k, v in d.items() if k != 'examples' or v}
    return d


def lastjson_line(name):
    p = os.path.join(HERE, name)
    if not os.path.exists(p):
        return None
    out = None
    for line in open(p):
        line = line.strip()
        if line.startswith('FINAL '):
            line = line[6:]
        if line.startswith('{'):
            try:
                out = json.loads(line)
            except Exception:
                pass
    return out


res = {
    'claim': 'C5 (track M2): encoding vs class semantics, all-c=0 agreement with graph_sat, checker mutations',
    'reproductions_of_track_commands': {
        'enc_test_P4_seed21': lastjson_line('repro_enc_test_P4_seed21.log'),
        'equiv_c0_P4_B11_seed4': lastjson_line('repro_equiv_c0_P4.log'),
        'mutation_test_seed3': lastjson_line('repro_mutation_test_seed3.log'),
    },
    'other_reproductions': {k: lastjson_line(os.path.basename(k)) for k in sorted(glob.glob(os.path.join(HERE, 'repro2_*.log')))},
    'exhaustive_per_group_per_word': {
        'P4_with_Q6': lastjson_line('exh_P4_q6.log'),
        'P5_with_Q6': lastjson_line('exh_P5_q6.log'),
        'P5_with_Q6_seed404': lastjson_line('exh_P5_q6_seed404.log'),
        'P4_without_Q6_in_sampler': lastjson_line('exh_P4_noq6.log'),
    },
    'q6_scope_example': lastjson_line('q6_scope_example.log'),
    'enc_test_soundness_words_P4_seed21': lastjson_line('enc_sound_words_P4_seed21.log'),
    'c0_bidirectional': {os.path.basename(k): lastjson_line(os.path.basename(k)) for k in sorted(glob.glob(os.path.join(HERE, 'c0_bidir_*.log')))},
    'mutant_power': {os.path.basename(k): lastjson_line(os.path.basename(k)) for k in sorted(glob.glob(os.path.join(HERE, 'power_*.log')))},
    'extra_mutations': {os.path.basename(k): lastjson_line(os.path.basename(k)) for k in sorted(glob.glob(os.path.join(HERE, 'extra_mut_*.log')))},
}
res['verdict'] = {
    'refuted': False,
    'overstated': True,
    'labels': {
        'encoding_equals_Config_on_Q1-Q4+Q6_consistent_assignments': 'exact argument (proof sketch in the structured report) + numerical/sampled per-group per-word SAT checks, 0 disagreements',
        'c0_agreement_with_graph_sat': 'clause-by-clause inspection + sampled SAT agreement both directions, 0 disagreements',
        'checker_rejects_corruptions': 'negative-control sampling (track kinds reproduced + 9 extra kinds), all rejected; rules re-derived by hand',
    },
    'findings': [
        'All three track commands reproduce exactly (enc_test P4 seed 21: 1000/1000, 3996/3996; equiv_c0 P4: 200/200, sat 162; mutation_test: 800/800).',
        'Exhaustive per-group/per-word re-test: P4 1500 configs (429,000 validity + 3,801,897 exclusion + 90,000 multi-group checks), P5 138 configs in two time-capped runs (77,280 validity + 1,609,875 exclusion + 8,280 multi-group checks): 0 CNF-vs-semantics and 0 Config-vs-independent-semantics disagreements.',
        'Scope: agreement needs Q6 consistency; Q6 is not in the proof CNF. On Q6-violating assignments (allowed by the proof CNF) the CNF is strictly weaker than Config (3,271 one-directional disagreements in 300 no-Q6 samples, all in Q6-violating samples; hand example q6_scope_example). Harmless for UNSAT proofs because Q6 is a valid rule; soundness holds even without Q6.',
        'enc_test.py soundness half is near-vacuous: its tested words are, by the greedy stopping rule, excludable by no valid group (3,996/3,996 such words, 0 with an internal edge), so the served/coincidence path can never fire; planted unsound bugs B1 (serve along a coincidence without a group) and B2 (served unconstrained) pass enc_test 300/300 complete, 1200/1200 sound. The exhaustive re-test flags them (8,215 and 14,686 disagreements). enc_test completeness half does detect B3, B5, B6; B4 is detected by its soundness half.',
        'equiv_c0 samples only graph_sat models; bidirectional re-test (cmodel c=0 models, random valid group sets, perturbations): P4 1600/1600, P5 480/480 agree.',
        'Archived P5 numbers are not seed-reproducible (equiv_c0 P5 seed 4 gives sat 77 vs archived 72; enc_test P5 seed 3 gives groups 100 vs 84) - seeds not recorded; pass rates reproduce. The archived 400/400 branch mutation run used a 590-certificate snapshot; the folder now has 1093; reruns give 400/400 (seeds 3, 11).',
    ],
    'caps': 'P5 exhaustive runs time-capped (900 s, 420 s); sampling is not exhaustive over (E, C).',
}
json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
print(json.dumps(res, default=str)[:6000])
