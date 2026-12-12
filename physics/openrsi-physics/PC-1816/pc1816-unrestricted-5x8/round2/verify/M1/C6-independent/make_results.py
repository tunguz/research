#!/usr/bin/env python3
"""Collect the C6 verification results into results.json."""
import json, os, glob
H = os.path.dirname(os.path.abspath(__file__))
def J(p):
    p = os.path.join(H, p)
    return json.load(open(p)) if os.path.exists(p) else None
def T(p):
    p = os.path.join(H, p)
    return open(p).read().strip() if os.path.exists(p) else None
strip = lambda d: {k: v for k, v in d.items() if k not in ('model_edges', 'model_groups', 'blocks', 'only_in_track_examples', 'only_in_independent_examples')} if d else d
res = {
 'claim': 'C6 (track M1): core-free proofs in the distinct-ray steered-basis model for 4x11, every 4xB, every 3xB; closure has no distinct-ray schema; ablation at P=4 (perp/pole/trans/eigen needed, chain redundant).',
 'checks': {
  'own_rup_checker_on_track_proofs': {
    'label': 'exact (independent forward RUP checker rupcheck.c, deletions ignored)',
    'P4B11_M1': T('logs/rup_P4B11_M1.log'), 'P4Ball_M1': T('logs/rup_P4Ball_M1.log'), 'P3Ball_M1': T('logs/rup_P3Ball_M1.log'),
    'negative_controls_on_P4Ball_proof': T('logs/rup_negative_controls.log')},
  'track_cnf_vs_independent_generator': {
    'label': 'exact (clause-by-clause comparison over semantic names through the track varmap)',
    'P4B11_M1': strip(J('runs/compare_P4B11_M1.json')), 'P4Ball_M1': strip(J('runs/compare_P4Ball_M1.json')),
    'P3Ball_M1': strip(J('runs/compare_P3Ball_M1.json'))},
  'lex_leader_premises': {
    'label': 'exact (own structural check of every lex block + relabelling search + invariance of the semantic formula)',
    'P4B11_M1': strip(J('runs/lexcheck_P4B11_M1.json')), 'P4Ball_M1': strip(J('runs/lexcheck_P4Ball_M1.json')),
    'P3Ball_M1': strip(J('runs/lexcheck_P3Ball_M1.json'))},
  'cardinality_counter_P4B11': {'label': 'sampled (not needed: P4Ball implies 4x11)', 'result': J('runs/cardcheck_P4B11_M1.json')},
  'lex_free_independent_proofs': {
    'label': 'exact for P3 (own generator, maplechrono DRUP proof, own checker); P4 attempts listed with outcome',
    'P3all_minisat22': strip(J('runs/P3all_minisat22.json')), 'P3all_maplechrono': strip(J('runs/P3all_maplechrono.json')),
    'P3all_proof_check': T('logs/rup_P3all_nolex.log'),
    'P4all_minisat22_log': T('logs/P4all_minisat22.log'),
    'P4all_maplechrono_first_attempt_log': T('logs/P4all_maplechrono.log'),
    'P4all_maplechrono_proof_run': strip(J('runs/P4all_nolex_maplechrono_proof.json')),
    'P4all_maplechrono_proof_run_log': T('logs/P4all_nolex_maplechrono_proof.log'),
    'P4all_cadical153_proof_run_log': T('logs/P4all_nolex_cadical153_proof.log')[-400:] if T('logs/P4all_nolex_cadical153_proof.log') else None,
    'P4all_summary': 'no symmetry-free P=4 verdict: minisat22 ~10.5 min (stopped), maplechrono 900 s timeout, cadical153 ~25 min (stopped); the P=4 exact result therefore rests on the lex-leader block, whose premises were verified independently'},
  'ablation_P4_all_B': {
    'label': 'own formula + verified lex block, maplechrono; SAT models re-checked clause by clause; chain-removed UNSAT proof checked with own checker',
    **{g: strip(J(f'ablation/abl_{g}_maplechrono.json')) for g in ('perp', 'pole', 'trans', 'eigen', 'chain')},
    'chain_removed_proof_check': T('logs/rup_abl_chain.log'),
    'chain_removed_proof_recheck_from_stored_gz': T('logs/rup_abl_chain_recheck_gz.log')},
  'ablation_P4_B11': {
    'label': 'own formula + own at-most-11 counter + verified lex block, maplechrono (chain-removed UNSAT also implied by the all-B proof)',
    **{g: strip(J(f'ablation/abl11_{g}_maplechrono.json')) for g in ('perp', 'pole', 'trans', 'eigen', 'chain')}},
  'schema_soundness_numerical': {
    'label': 'numerical (degenerate structured realizations; sine-based parallelism test, tol 1e-8); hand proofs in the report',
    'coincident_rays_allowed': J('runs/schema_numeric_coincident_allowed.json'),
    'distinct_ray_mode': J('runs/schema_numeric_distinct.json'),
    'note': 'a first run with a 1-|cos| parallelism test gave spurious violations (near-parallel vectors from powers of K); diagnosed by schema_debug.py, test corrected'},
 },
}
json.dump(res, open(os.path.join(H, 'results.json'), 'w'), indent=1)
print('written')
