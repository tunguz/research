"""Assemble results.json for the L3 adversarial source check (reads the JSON/log outputs in this folder)."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    p = os.path.join(HERE, name)
    if os.path.exists(p):
        with open(p) as fh:
            return json.load(fh)
    return None


oc = load('orientation_check.json') or {}
sw = load('orientation_sweep.json') or {}
bm_log = open(os.path.join(HERE, 'bases_match_check.log')).read().strip()

res = {
    'claim_id': 'L3',
    'verdict': {'refuted': False, 'overstated': True},
    'source_checks': [
        {'item': 'arXiv:2604.26605v1 exists; title "All pure entangled states can lead to fully nonlocal correlations"; '
                 'authors Renner, Lobo, Konderak, Augusiak, Acin (order as cited); v1 29 Apr 2026, only version; no journal ref',
         'status': 'confirmed (WebFetch of arxiv.org/abs/2604.26605 and /abs/2604.26605v1)'},
        {'item': 'Theorem 2 is in Sec. III, "only if" direction proved in App. B (Proof of Theorem 2); iff statement',
         'status': 'confirmed',
         'caveat': 'Theorem 2 reads: a bipartite state is fully nonlocal iff THERE EXIST MEASUREMENTS FOR ALICE such that all '
                   'sets of Bob post-measurement states (one per Alice word) are antidistinguishable. The claim drops the '
                   'existential quantifier. The project W is the fixed-Alice, pure-state specialization; the Sec. III '
                   'sufficiency and the App. B necessity arguments both work for fixed Alice measurements, so the '
                   'identification with W is correct in that form. Text after the theorem: Bob may need (m_A)^n settings.'},
        {'item': 'Theorem 1 = Johnston-Russo-Sikora [32, Cor. 5.3]: ||Gram||_F <= n/sqrt2 implies antidistinguishable',
         'status': 'confirmed in arXiv:2311.17047v2 (Quantum 9, 1622 (2025)), Cor. 5.3 (from Thm 5.1); pairwise bound is Cor. 5.4'},
        {'item': 'App. F: state sum_i sqrt(lambda_i)|ii>, five bases U_1..U_5 of Eq. (57) attributed to Ref. [16] = '
                 'Cabello, Simplest Kochen-Specker Set, PRL 135, 190203 (2025); Eqs. (58),(60),(61),(63),(64); Result Eq. (62): '
                 '(22 - sqrt259)/18 <= lambda_min <= 1/3, lambda = Schmidt weights; Frobenius threshold 25/2 (n = 5); '
                 'no Bob setting count stated',
         'status': 'confirmed; algebra of Eqs. (58)-(64) re-derived by hand; Eq. (60) checked numerically (eq60_ok)'},
        {'item': 'Eq. (57) bases = Cabello five Alice bases',
         'status': 'confirmed: Cabello arXiv:2508.07335v3 lists x=0..4; its x=3 third vector (w^2, w, 1) is not orthogonal '
                   'to (1, -w, w^2) (typo); Renner Eq. (57) U_4 = diag(1,-1,1) U_2 is the corrected version. The kit control '
                   'equals Eq. (57) exactly (bases_match_check.py): ' + bm_log},
        {'item': 'Theorem 3 (Sec. V, Eqs. 26-29) in d = 3 with n = 4 MUBs holds iff lambda_max = lambda_min = 1/3 '
                 '("tells us nothing about partially entangled states")',
         'status': 'confirmed (main-text wording); consistent with, not a proof of, the project W = {I/3} for four MUBs'},
        {'item': 'Consistency with kit cap Tr G^2 <= 661/1800 (PROOF.md Sec. 2) and diagonal condition 3x <= 4z',
         'status': 'reproduced: rerun_consistency_script.log identical to track log (CONSISTENT); exact integer check '
                   '(533 - 32 sqrt259)/54 < 661/1800 in bases_match_check.py. Purity and the Schur-Horn bound on the '
                   'diagonal make this hold for every orientation of G.'},
    ],
    'orientation_gap': {
        'statement': 'Renner App. F certifies G = diag(lambda) in Alice\'s computational (basis-1) frame only: Eq. (61) for '
                     'x = 1 uses that Bob\'s conditional state for a basis-1 outcome is |a>. In project language (fixed Alice '
                     'bases, W a set of matrices G), "every state with lambda_min >= m is in W" for all orientations is NOT '
                     'what App. F proves.',
        'numerical_frobenius_scan': {
            'directions_scanned': oc.get('frob_scan_n'), 'directions_with_some_word_above_25_over_2': oc.get('frob_scan_n_fail'),
            'adversarial_max_frob2': oc.get('frob_adversarial_best'), 'diag_extreme_max_frob2': oc.get('diag_extreme_max_frob2'),
            'renner_bound_at_m': oc.get('renner_bound_at_m'), 'I3_max_frob2': oc.get('I3_max_frob2')},
        'numerical_sdp_check': {
            'label': 'numerical (Clarabel SDP, floating point)',
            'diag_extreme_min_margin_all_words': oc.get('diag_extreme_all_word_margins_min'),
            'adversarial_G_min_margin_all_words': oc.get('adversarial_G_all_word_margins_min'),
            'sweep_n_directions': sw.get('n_directions'),
            'sweep_all_excludable': sw.get('all_words_all_directions_excludable'),
            'sweep_global_min_margin': sw.get('global_min_margin'),
            'sweep_global_min_at': sw.get('global_min_at'),
            'sweep_directions_with_frob_fail': sw.get('n_directions_with_frob_fail')},
        'interpretation': 'Renner\'s Frobenius argument fails at most non-diagonal orientations of the extreme spectrum, yet the '
                          'single-word SDP finds every word excludable with a clear positive margin at every orientation sampled. '
                          'So the orientation-free inclusion {G : lambda_min(G) >= m} in W appears true (numerical, sampled and '
                          'locally optimized, not exact), but it is not a literature result.'},
    'caps_and_limitations': [
        'All source text read through WebFetch (model-generated summaries of HTML; equations reproduced by the summarizer). '
        'Offsets used for 2604.26605v1 HTML: 0, 25000, 60000, 100000; abstract pages for 2604.26605, 2311.17047; '
        'HTML of 2311.17047v2 and 2508.07335v3. No PDFs, no downloads.',
        'Orientation sweep: extreme points G_v only (sufficient by convexity of W and of R_m); 20120 directions for the '
        'Frobenius scan plus 40 Nelder-Mead starts; full 243-word SDP margins at the directions listed in '
        'orientation_sweep.json and at the adversarial G of orientation_check.json. Not an exhaustive or exact certificate.',
        'Margin t = max{t : G - tI in C({w})}; its sign decides membership because I/3 is in every single-word cone '
        '(margins at I/3 equal 1/3 for all 243 words).',
        'One Clarabel solve in the 80-direction sweep (19,440 SDPs) returned "Solution may be inaccurate" (see '
        'orientation_sweep.log); it was not re-solved. All recorded margins are >= 0.1623.',
    ],
    'files': ['results.json', 'build_results.py', 'rerun_consistency_script.log', 'bases_match_check.py', 'bases_match_check.log',
              'orientation_check.py', 'orientation_check.log', 'orientation_check.json', 'orientation_check.stdout.log',
              'orientation_sweep.py', 'orientation_sweep.log', 'orientation_sweep.json'],
}
with open(os.path.join(HERE, 'results.json'), 'w') as fh:
    json.dump(res, fh, indent=1, default=str)
print('wrote results.json')
