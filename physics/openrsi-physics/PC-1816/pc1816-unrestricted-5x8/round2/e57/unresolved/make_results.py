#!/usr/bin/env python3
"""Assemble results.json for track E1 from the files in this folder."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name, default=None):
    p = os.path.join(HERE, name)
    if not os.path.exists(p):
        return default
    with open(p) as f:
        return json.load(f)


def main():
    orbit_scan = load('orbit_scan.json', [])
    clique = load('clique.json', {})
    pairs = load('pairs_graph.json', {})
    fcl = load('fclique_0-2-4-5-6.json', {})
    cgsub = load('cg_sub_02456.json', {})
    certs = {}
    for name in ('cert_I.json', 'cert_I36.json', 'cert_I41.json', 'cert_P42.json', 'cert_P435.json', 'cert_W.json',
                 'cert_member.json'):
        d = load(name)
        if d is None:
            continue
        if name == 'cert_W.json':
            certs[name] = {'tight_words': len(d['tight'])}
        elif name == 'cert_member.json':
            certs[name] = {'words_with_exact_excluding_POVM': len(d['words']),
                           'max_terms': max(len(x['terms']) for x in d['words'])}
        elif name in ('cert_P42.json', 'cert_P435.json'):
            certs[name] = {'test_words': len(d['test_set']), 'total_weight': sum(d['weights']), 'U': d['U'],
                           'bound_fraction': '%d/%d' % (sum(d['weights']), d['U']),
                           'incompatible_pairs': len(d['incompatible_pairs']), 'n_certificates': len(d['certs'])}
        else:
            w = d.get('weights', [1] * len(d['test_set']))
            U = d.get('U', d['k'] - 1)
            certs[name] = {'test_words': len(d['test_set']), 'total_weight': sum(w), 'U': U,
                           'bound_fraction': '%d/%d' % (sum(w), U), 'n_certificates': len(d['certs']),
                           'stats': d.get('stats')}
    cgext = load('cg_sub_ext.json', {})
    res = {
        'track': 'E1',
        'summary': ('E57 six-basis orbit [10,11,12,14,16,19] is excluded for 6x7 at EVERY state. Exact: (i) W, the set '
                    'of marginals G at which every Alice word is excludable, equals {I/3} (18 tight single-word duals in '
                    'Z[sqrt(-3)] positively span the traceless matrices, and every word has an explicit excluding POVM at '
                    'G = I); (ii) at G = I a weighted test set of 126 words (weights 4,20,24,4,1 on five word orbits, '
                    'total 1044) has at most weight 24 excluded by any single Bob POVM, so >= 44 Bob settings and '
                    'fractional cover >= 87/2. Together: >= 44 Bob settings for any shared state and arbitrary Bob POVMs. '
                    'Numerical: fractional cover at G = I in [43.5, 49.5].'),
        'regeneration': [
            'VENV/bin/python make_cert_I.py cert_I.json 2,4,6 6',
            'VENV/bin/python make_cert_I.py cert_I36.json 2,4 2',
            'VENV/bin/python pairs.py && VENV/bin/python clique.py 600 && VENV/bin/python -c "import json, make_cert_I as M; '
            'M.main(\'cert_I41.json\', words=json.load(open(\'clique.json\'))[\'clique\'], k=2)"',
            'VENV/bin/python make_cert_pairs.py cert_P42.json',
            'VENV/bin/python make_cert_pairs.py cert_P435.json 0:4,2:20,4:24,5:4,6:1 24',
            'VENV/bin/python make_cert_W.py cert_W.json',
            'VENV/bin/python make_cert_member.py cert_member.json && VENV/bin/python member_tight.py',
            'VENV/bin/python cg_sub.py cg_sub_02456.json 0,2,4,5,6 60 300   (converges to 43.5 in 2 iterations, ~17 min)',
            'orbit numbers refer to core.Engine().orbits (deterministic); orbit 0 = orbit of (0,0,0,0,0,0), 2 = (0,0,0,0,0,2), '
            '4 = (0,0,0,1,0,0), 5 = (0,0,0,1,0,1), 6 = (0,0,0,1,0,2)',
        ],
        'how_to_check': [
            'python3 -B verify_e1.py cert_P435.json cert_W.json cert_member.json',
            'python3 -B verify_e1_alt.py cert_P435.json cert_W.json cert_member.json',
            'python3 -B negative_controls.py',
            'VENV/bin/python xcheck_P435.py ; VENV/bin/python xcheck_clique.py   (VENV = scratch venv with cvxpy)',
        ],
        'configuration': {
            'library': 'e57', 'basis_indices': [10, 11, 12, 14, 16, 19],
            'bases_sixth_root_exponents': load('cert_W.json', {}).get('bases'),
            'note': 'ray = (zeta^k0, zeta^k1, zeta^k2)/sqrt3 with zeta = exp(i pi/3); all 18 rays unimodular; '
                    'no cross-setting orthogonality',
            'stabilizer_word_permutations': 36,
            'word_orbits': '28 orbits: 1 of size 9, 14 of size 18, 13 of size 36',
            'generators': {'lines': 108, 'lines_detail': '18 Alice rays (perpendicular to two rays of their own basis), '
                           '81 lines with 2 incidences in different bases, 9 lines with 4 incidences in 4 bases',
                           'planes': 18},
        },
        'results': {
            'W_contained_in_I3': {
                'label': 'exact',
                'statement': 'W = {G : every Alice word excludable at G} is contained in {I/3}: only the maximally '
                             'entangled state can host a perfect game with these Alice measurements.',
                'certificate': 'cert_W.json: 18 tight single-word duals H_w (words of the orbit of (0,0,0,0,0,0)), '
                               'Tr H_w = 0, PSD on all six planes of w; sum c_w H_w = 0 with c_w in {1,2}; rank 8.',
                'check': 'python3 -B verify_e1.py cert_I41.json cert_W.json ; python3 -B verify_e1_alt.py cert_I41.json cert_W.json',
            },
            'I3_in_W': {
                'label': 'exact',
                'statement': 'every one of the 729 words has an explicit exact Bob POVM at G = I excluding it '
                             '(cert_member.json: special lines, plus kernel vectors of the tight duals for the 18 '
                             'words of the orbit of (0,0,0,1,0,0)), so I/3 is in W; with W_contained_in_I3: W = {I/3}. '
                             'Numerically also: 16 random support directions of W all give 0 (w_probe.json).',
                'check': 'python3 -B verify_e1.py cert_P435.json cert_W.json cert_member.json',
            },
            'G_I_lower_bounds': {
                'label': 'exact',
                'statements': [
                    '72 words (orbits 2,4,6): every Bob POVM excludes at most 5 -> >= 15 settings, fractional >= 72/5',
                    '36 words (orbits 2 and 4): pairwise not jointly excludable -> >= 36 settings, fractional >= 36',
                    '41 words (max pair clique): pairwise not jointly excludable -> >= 41 settings, fractional >= 41',
                    '90 words, weights 1/5/6/1 on orbits 0/2/4/5 (sum 252): 3780 pairs certified not jointly '
                    'excludable and every clique of the remaining 225 pairs has weight <= 6 -> every Bob POVM '
                    'excludes weight <= 6 -> >= 42 settings, fractional >= 42 (cert_P42.json)',
                    '126 words, weights 4/20/24/4/1 on orbits 0/2/4/5/6 (sum 1044): 7182 certified incompatible '
                    'pairs plus 144 certified minimal heavy triples -> every Bob POVM excludes weight <= 24 -> '
                    '>= 44 settings, fractional >= 87/2 = 43.5 (cert_P435.json; these weights are the converged '
                    'LP dual of cg_sub on those 126 words)',
                ],
                'certificates': certs,
            },
            'any_state_conclusion': {
                'label': 'exact',
                'statement': 'For Alice bases E57 [10,11,12,14,16,19] (fixed projective measurements), any shared '
                             'two-qutrit state and arbitrary finite Bob POVMs, a perfect game needs at least 44 Bob '
                             'settings; in particular 6x7 (and 6xB for every B <= 43) is impossible for this orbit.',
                'check': 'python3 -B verify_e1.py cert_P435.json cert_W.json ; python3 -B verify_e1_alt.py cert_P435.json cert_W.json',
            },
            'numerical_context': {
                'uniform_max_excludable_set': 144,
                'uniform_max_note': '4 Alice rays of 4 different bases used as Bob vectors (weighted tight frame); '
                                    'uniform Farley bound 729/144 = 5.06 is not enough',
                'orbit_scan': orbit_scan,
                'pair_graph': {'incompatible': pairs.get('incompatible'), 'compatible': pairs.get('compatible'),
                               'undecided': pairs.get('undecided')},
                'max_pair_clique': {'size': clique.get('size'), 'complete': clique.get('complete'),
                                    'nodes': clique.get('nodes'), 'words': clique.get('clique')},
                'pair_relaxation_symmetric': {'orbits': fcl.get('orbits'), 'mu_orbit': fcl.get('mu_orbit'),
                                              'bound': fcl.get('bound')},
                'fractional_cover_W0_column_generation': {k: cgsub.get(k) for k in ('orbits', 'n_words', 'hist')}
                if cgsub else None,
                'fractional_cover_W0_converged_value': (cgsub.get('best') or {}).get('converged_lp'),
                'fractional_cover_extended_subset_column_generation': {k: cgext.get(k) for k in ('orbits', 'n_words', 'hist', 'best')}
                if cgext else None,
                'fractional_cover_full_upper_bound_round1': 49.5,
                'fractional_cover_interval_at_G_I': '[87/2 (exact), 49.5 (numerical restricted LP of round one)]',
                'cross_checks': {
                    'xcheck_min6': 'cvxpy/Clarabel (povm_check.Cone): 7576 orbit reps of the 269316 minimal 6-subsets of S72: 0 feasible',
                    'xcheck_clique': load('xcheck_clique.json'),
                    'xcheck_P435': load('xcheck_P435.json'),
                    'negative_controls': '36 mutated certificates (18 mutations x 2 verifiers), all rejected (logs/negative_controls.log)',
                },
                'stopped_or_superseded_runs': [
                    'cg_e1.py run 1 (target 7.05): iteration 0 complete (uniform Farley 729/144 = 5.0625), killed during iteration 1 (superseded)',
                    'cg_e1.py run 2 (target 20): killed during iteration 0 (queue memory growth; superseded)',
                    'cg_sub2.py extended subset (orbits 0,2,4,5,6,8,9,15,18,19,24): stopped during iteration 0 pricing '
                    '(400k nodes, queue 2.0M, top key 5.94 > cutoff 1); no result',
                    'fclique.py all orbits: stopped (separation on the dense full compatibility graph too slow)',
                    'make_cert_I.py weighted closed-set build for 42: stopped (too slow); replaced by make_cert_pairs.py',
                    'make_cert_W.py first version: exact recognition failed for one orbit-4 word; orbit 0 alone suffices',
                ],
            },
        },
    }
    with open(os.path.join(HERE, 'results.json'), 'w') as f:
        json.dump(res, f, indent=1)
    print('results.json written')


if __name__ == '__main__':
    main()
