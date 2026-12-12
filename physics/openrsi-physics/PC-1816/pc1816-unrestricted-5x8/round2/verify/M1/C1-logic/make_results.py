#!/usr/bin/env python3
"""Collects the C1-logic verification outputs into results.json (C1-logic verifier for track M1)."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def load(p):
    p = os.path.join(HERE, p)
    if not os.path.exists(p):
        return None
    try:
        return json.load(open(p))
    except Exception:
        return open(p).read().strip().splitlines()


def lastjson(p):
    p = os.path.join(HERE, p)
    if not os.path.exists(p):
        return None
    out = []
    for line in open(p):
        line = line.strip()
        if line.startswith('{'):
            out.append(json.loads(line))
    return out


res = {
    'claim': 'M1/C1 (exact): steered-basis model without the distinct-ray assumption; no pseudo-telepathy game '
             'with 3 or 4 Alice settings for any number of Bob settings (4x10, 4x11 excluded in the model)',
    'lens': 'logic audit of proof and code',
    'verdict': {'refuted': False, 'overstated': False, 'confidence': 'high'},
    'files_checked_sha256': {
        'P4Ball_coinc_M1.cnf.gz': 'b44ce4cbf63da4e4f9c4e321c7a159de4b86cf545c22c571525b37d816ee04f2',
        'P4Ball_coinc_M1.drat.gz': '70a58c35d8478160d8fd6bdd6c635d0f062e8f073c26fc0f34cccec73d9eac35',
        'P3Ball_coinc_M1.cnf.gz': 'a034597eb6ed6de80ec7709f6eebea721681d5901666c06028b919c99a6db788',
        'P3Ball_coinc_M1.drat.gz': '6c753aa90b8f0c9006b59c3e91d378ba938a6b89d99fe27ac712050cfde752d2',
        'note': 'copies in files/ are byte-identical to the track proof/ files at 09:20 EST'},
    'reproduced_track_checks': {
        'drup_check_recompiled_from_source': 'P4: 654,958 lemmas, 0 failures, top-level conflict at lemma 653,958, '
                                             'VERIFIED (16 s); P3: conflict at lemma 26,945, VERIFIED',
        'indep_rup_minisat': 'P4: 653,958 lemmas checked, 0 failures, VERIFIED (61.5 s); P3: 26,945, VERIFIED',
        'check_closure_cnf_no_distinct': 'P4: 325,998 closure + 621 C4\' + 108 zdef clauses valid, no distinct-ray '
                                         'schema, no aux leaks; P3: 100,116 closure-section clauses valid',
        'lex_premise_m1_coincident': 'P4: group order 31,104, 11 generators preserve 338,814 semantic clauses, lex '
                                     '== symbreak, model sections == regenerated coincident_model.build, 0 counter '
                                     'clauses (B=174 = all groups), lex_leq 10,160 brute-force cases OK; P3: order '
                                     '1,296, 101,673 clauses invariant; LEX-LEADER PREMISES HOLD for both',
        'logs': ['proofchecks.log', 'closure_check.log', 'lexpremise.log']},
    'varmap_integrity': 'P4: 16,757 variables used = varmap size, injective, none missing; P3: 5,669, same',
    'independent_checks': {
        'semantic_positive_control': {
            'what': 'every non-lex, non-coverage clause evaluated on the exact semantic assignment of random exact '
                    'rational configurations (K = I, diagonal incl. repeated eigenvalues, general integer PD K; '
                    'K-orthogonal bases from pools closed under K^{+-1}, Euclidean and K-perpendiculars; many '
                    'coincident rays and cross orthogonalities)',
            'P4': load('semantic_control_P4.json'),
            'P3': load('semantic_control_P3.json'),
            'P4_flavours_nonidentity_K': load('semantic_control_flavours_P4.json'),
            'note': "field 'configs_with_eigvec_nontrivialK' is an unused placeholder (always 0)"},
        'geometric_exclusion_check': {
            'what': 'actual exact Bob bases T1 (generic completion), T2, T3; actual word exclusions vs model coverage '
                    'with all groups; in-scope exclusions must all be model-covered',
            'P3': load('geometric_exclusion_P3.json'),
            'P4': load('geometric_exclusion_P4.json')},
        'solver_variants': lastjson('solve_variants.log'),
        'P4_no_lex_cadical_wlog_edge': lastjson('solve_P4_nolex.log'),
        'P4_no_lex_glucose_wlog_edge': lastjson('solve_P4_nolex_glucose.log'),
        'P4_no_lex_note': 'CNF minus the lex section plus the single WLOG unit e((0,0),(1,0)) (every game has a '
                          'cross edge; relabel it).  CaDiCaL: UNSAT in 410 s WITHOUT proof logging (solver answer '
                          'only, not DRAT-checked: a proof of a 410 s run could not be checked within the wall '
                          'time); glucose4: timeout at 600 s.  Corroborates that the P=4 verdict does not hinge on '
                          'the lex clauses, but is not an exact certificate.',
        'P3_no_lex_DRAT': {'cnf': 'files/P3_nolex.cnf.gz (P3 CNF minus 464 lex clauses, 101,673 clauses)',
                           'proof': 'files/P3_nolex.drat.gz (113,019 lines)',
                           'drup_check_mine': 'VERIFIED, 0 failures, top-level conflict at lemma 45,131',
                           'indep_rup': 'VERIFIED, 45,131 lemmas, 0 failures',
                           'meaning': 'the P=3 statement is exact without the lex-leader step'}},
    'audit_conclusions': [
        'All 12 closure schemas (set, pos, trans, chain, chaineig, eigR, eigP, pole, ind, hdef, perp; dr unused) '
        're-proved by hand for Hermitian PD K and K-orthonormal settings without distinct rays; perp uses the '
        'I(b,c) witness (b = lam K^j c would make every b^*K^r c nonzero) or same-setting independence.',
        "C4' (4-cycle forces p~r or q~s) and rule 2 are valid with coincident rays; rule 3 (no hexagon) and "
        'rule 1 are correctly dropped.',
        'Coverage: with B = 174 (P=4) / 63 (P=3) every vertex is served, so the z/sc coincidence machinery is '
        'irrelevant; the coverage reduces to: every word contains a cross-setting orthogonal pair, or a cross '
        'triangle disjoint from it dominates it.  This is exactly the set of in-scope T1/T2/T3 exclusions '
        '(T2 in-scope exclusions are contained in T1 ones; T1(v) with a coincident ray u ~ v in the word is '
        'counted by c(t,u)).',
        'Lex-leader soundness also follows semantically, independent of syntactic invariance: every non-lex '
        'clause is valid for every realization, relabelling a realization gives a realization, and the '
        'lex-least relabelling satisfies e <=_lex sigma(e) for each generator.',
        'P=3 does not need the lex-leader step at all (CNF minus lex: UNSAT, DRAT proof checked by both checkers). '
        'P=4 relies on it for the exact certificate; a symmetry-light re-solve (no lex, one WLOG unit) is also '
        'UNSAT (CaDiCaL, 410 s, not proof-checked).',
        "Nits (not affecting C1): 'every clause is schema-checked' is loose - base model clauses are validated by "
        'equality with regenerated coincident_model.build, not by an independent schema checker (checked here by '
        'hand and by the semantic control); coinc_crosscheck compares the CNF with a combinatorial re-statement '
        'of the same semantics, not with geometry (geometric check done here); the negative controls were run on '
        'the distinct-ray P4B11_M1 files, not on the coincident-model files.'],
}
json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
print('written results.json')
