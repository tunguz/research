#!/usr/bin/env python3
"""Collect the verifier's results for claim M1/C1 into results.json."""
import json, os, glob
here = os.path.dirname(os.path.abspath(__file__))
J = lambda f: json.load(open(os.path.join(here, f))) if os.path.exists(os.path.join(here, f)) else None
res = {
 'claim': 'M1/C1: steered-basis model without distinct-ray assumption: no 3- or 4-setting pseudo-telepathy game for any number of Bob settings',
 'verdict': 'confirmed (not refuted, not overstated)',
 'independent_encoding': {
   'script': 'my_enc.py (written from scratch; own derivation of every rule; B = infinity coverage: word excluded iff it contains a cross edge or is T3-excluded by a disjoint triangle)',
   'P3_no_symmetry_breaking': J('myenc_P3_nolex.json'),
   'P3_lex': J('myenc_P3.json'),
   'P4_lex_343_group_elements': J('myenc_P4.json'),
   'P4_no_symmetry_breaking': {k: J('myenc_P4_nolex.json')[k] for k in ('result', 'solve_seconds', 'semantic_clauses', 'lex_clauses', 'solver')} if J('myenc_P4_nolex.json') else None,
   'P4_no_symmetry_breaking_note': 'CaDiCaL 1.9.5 via pysat, UNSAT after 1381 s with NO symmetry breaking; no DRAT proof was logged for this run (time budget); glucose4 and lingeling symmetry-free attempts were stopped unfinished',
   'P3_sameset_extension_no_symmetry_breaking': J('myenc_P3_sameset_nolex.json'),
   'P4_sameset_extension_lex': J('myenc_P4_sameset.json'),
   'other_solvers': {'P3': J('myenc_P3_resolve.json'), 'P4': J('myenc_P4_resolve.json')},
   'lex_encoder_bruteforce_test': 'passed (3000 random cases, all assignments)',
   'invariance': 'all non-lex clauses invariant under the 11 (P=4) / 8 (P=3) generators of the relabelling group (0 failures); every lex group element is a product of these',
 },
 'proof_checks_own_checker_myrup_c': {
   'note': 'myrup.c: forward RUP checker written from scratch (deletions ignored, sound); negative control (half the CNF dropped) rejected with 501 failing lemmas',
   'mine_P3_lex': 'VERIFIED (770 lemmas)',
   'mine_P3_nolex': 'VERIFIED (40,884 lemmas)',
   'mine_P3_sameset_nolex': 'VERIFIED (44,598 lemmas)',
   'mine_P4_lex': 'VERIFIED (717,934 lemmas, 1,653,543 proof lines)',
   'mine_P4_sameset_lex': 'VERIFIED (760,812 lemmas)',
   'track_P4Ball_coinc_M1': 'VERIFIED: top-level conflict after lemma 653,958 (matches track), 1,416,833 DRAT lines',
   'track_P3Ball_coinc_M1': 'VERIFIED: conflict after lemma 26,945 (matches track)',
   'track_P4B11_coinc_M1': 'VERIFIED: conflict after lemma 640,438',
 },
 'track_lex_premise_independent': {'P4': J('inv_track_P4.json'), 'P3': J('inv_track_P3.json')},
 'exact_soundness_tests': {
   'description': 'exact rational (real) and Gaussian-rational (complex, Hermitian K) structured realizations; every non-lex, non-coverage clause evaluated on the semantic assignment; a violation would show unsoundness',
   'real': {f: {k: J(f)[k] for k in ('N', 'n_failures', 'skipped')} for f in ('sound_track_P3.json', 'sound_track_P4.json', 'sound_mine_P3.json', 'sound_mine_P4.json') if J(f)},
   'complex': {f: {k: J(f)[k] for k in ('N', 'n_failures', 'skipped')} for f in ('soundC_track_P3.json', 'soundC_track_P4.json', 'soundC_mine_P4.json') if J(f)},
 },
 'sanity': J('sanity.json'),
 'sanity_note': 'without the closure (rule2 + C4prime + coverage only) my formula is SAT for P=3 and P=4, so the metric-power closure does the work; my coverage clauses agree with a direct brute-force T1/T2/T3 exclusion rule on all random edge sets tested',
 'symmetry_free_P4': open(os.path.join(here, 'myenc_P4_nolex.log')).read().strip().splitlines()[-1] if os.path.exists(os.path.join(here, 'myenc_P4_nolex.log')) else None,
 'labels': {
   'P3 result': 'exact (independent encoding, no symmetry breaking, proof checked by own checker)',
   'P4 result': 'exact (independent encoding + own lex-leader with verified invariance, proof checked by own checker; confirmed by glucose4 and maplechrono); additionally UNSAT with no symmetry breaking at all (CaDiCaL, 1381 s, proof not logged); track proofs re-verified by own checker; track lex premises re-verified by own code',
   'soundness tests': 'numerical-style sampling evidence in exact arithmetic (finite sample of realizations); rule soundness itself by hand derivation',
 },
 'scope_notes': [
   'With all Bob settings available (B=174/63) T1(u) is available for every u, so the coincidence-induced extra exclusions add nothing: coverage reduces to "word contains a cross edge, or is T3-excluded".',
   'Extension (own encoding): counting same-setting orthogonality as well (T2/T3 bases with same-setting orthogonal pairs, T3 neighbours in the same setting) the formula stays UNSAT (P3 lex-free, P4 with lex), so that caveat is not needed for steered-basis Bob settings.',
   'Not covered (as stated in the claim): Bob vectors on special lines, general Bob POVMs, coincidental incidences (rays in span of a T2 pair), Alice POVMs.',
 ],
}
json.dump(res, open(os.path.join(here, 'results.json'), 'w'), indent=1)
print('ok')
