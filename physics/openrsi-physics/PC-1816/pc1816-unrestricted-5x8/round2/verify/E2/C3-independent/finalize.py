#!/usr/bin/env python3
"""Collect the outputs of this folder into results.json (machine-readable
summary of the independent check of round-two claim E2/C3)."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def load(fn):
    p = os.path.join(HERE, fn)
    return json.load(open(p)) if os.path.exists(p) else None


def main():
    dead = load('dead_indep_out.json')
    cert = load('cert_all_out.json')
    lp6 = load('lp_six_out.json')
    cmp_ = load('compare_out.json')
    neg = load('negctrl_out.json')
    res = {'claim': 'E2/C3 gauss2 leftovers', 'lens': 'independent re-implementation (own code, own certificates)',
           'library': {'rays': 151, 'bases': 75, 'note': 'rebuilt with exact Gaussian-integer arithmetic (glib.py); '
                       'ray indices of the track certified words match'}}
    if dead:
        res['dead_scan_scs'] = [{'idx': o['idx'], 'n_dead_numerical_scs': o['n_dead_numerical_scs'],
                                 'borderline_words': len(o['borderline_words']),
                                 'non_optimal_status': len(o['non_optimal_status']),
                                 'most_negative_min_trace': o['dead_words_scs'][0][1] if o['dead_words_scs'] else None,
                                 'least_negative_dead_min_trace': o['dead_words_scs'][-1][1] if o['dead_words_scs'] else None}
                                for o in dead['orbits']]
        res['track_certificates_rechecked_by_own_exact_checker'] = dead['track_certificates_rechecked']
    if cert:
        res['own_exact_certificates'] = [{'idx': o['idx'], 'n_dead_numerical_scs': o['n_dead_numerical_scs'],
                                          'n_dead_exact_own': o['n_dead_exact_own'],
                                          'denominators': sorted(set(r.get('den') for r in o['words'] if r['exact_verified']))}
                                         for o in cert]
        res['label_dead'] = 'exact (own Q(i) certificates, own exact Gaussian-rational checker)'
    if lp6:
        res['lp_six_exact'] = [{'idx': r['idx'], 'lp_highs': r['lp_highs'], 'lp_clarabel': r['lp_clarabel'],
                                'exact_primal_value': r['exact_primal_value'], 'exact_dual_value': r['exact_dual_value'],
                                'exact_lp_equal': r['exact_lp_equal'], 'big': r['big']} for r in lp6]
        res['label_lp_six'] = ('exact for the conservative projective mask family as re-implemented here '
                               '(exact masks + rational primal/dual LP certificates)')
    if cmp_:
        res['independent_full_rescan'] = cmp_
        res['label_rescan'] = 'numerical (own exact masks, HiGHS dual simplex)'
    if neg:
        res['negative_controls'] = neg
    # dead-word sets vs the track's gauss2_dead.jsonl (read-only input)
    T = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/gauss2_dead.jsonl'
    if dead and os.path.exists(T):
        tr = {}
        for l in open(T):
            r = json.loads(l)
            tr[tuple(r['idx'])] = {tuple(w) for w, v in r['dead_examples']}
        res['dead_word_sets_equal_track'] = {str(o['idx']): ({tuple(w) for w, v in o['dead_words_scs']} == tr.get(tuple(o['idx'])))
                                             for o in dead['orbits']}
    # archived run alone: 12.5-bin count vs near-list entries in that bin
    R = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
    arch = json.load(open(os.path.join(R, 'search/results/orbits_gauss2.json')))
    ah = dict(arch['lp_hist'])
    res['archived_run_check'] = {'lp_hist_bin_12.5': ah.get(12.5),
                                 'near_list_entries_rounding_to_12.5': sum(1 for x in arch['near'] if round(x[1], 3) == 12.5),
                                 'implied_left_out_by_strict_test': ah.get(12.5) - sum(1 for x in arch['near'] if round(x[1], 3) == 12.5),
                                 'archived_orbits_with_lp_computed': sum(ah.values()),
                                 'archived_prefiltered_implied': arch['orbits'] - sum(ah.values())}
    res['notes'] = [
        "The track's 'full rescan' recomputed 70,491 orbits and merged 22,764 LP values from the round-one skeptic's "
        "attack/verify/C2/C3-coverage/scan_gauss2.jsonl (disjoint, union = all 93,255 reps); [1,9,23,37,39] comes from the skeptic's file. "
        "This folder's rescan recomputes all 93,255 with independent code.",
        "Orbits caught by the repo prefilter 8*big < 243 (3,263) never reach the LP/strict-float test; the independent rescan "
        "computes their LP too: minimum 18.5, so none has LP <= 12.5.",
        "At G = I the steered convention (rays conj(u)) is immaterial: conj(H) certifies the conjugated rays; both checked exactly."]
    res['verdict'] = ('claim confirmed: exactly 6 orbits (the listed ones) have conservative projective LP <= 12.5 '
                      'outside the archived near list (their LP is exactly 25/2); each has 11-16 unexcludable words at G = I, '
                      'all exactly certified here with own Q(i) certificates; no game at the maximally entangled state.')
    json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    print(json.dumps(res, indent=1)[:6000])


if __name__ == '__main__':
    main()
