#!/usr/bin/env python3
"""Collect the K4 independent-verification outputs into results.json."""
import os, json, glob, collections

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    p = os.path.join(HERE, name)
    return json.load(open(p)) if os.path.exists(p) else None


def main():
    out = dict(claim='K4', verifier='K4-independent',
               labels=dict(all='numerical (floating point); independent code written from the proof text',
                           method='latitude integration with exact arc unions, all combinatorial breakpoints, '
                                  'cosine substitution + Gauss-Legendre; near-bound frames re-checked with '
                                  'scipy.quad on the breakpoint partition; Monte Carlo from the raw definition '
                                  'for validation'))
    v = load('validate.json')
    if v:
        out['validation'] = dict(extremal=v['extremal'], classification=v['classification'],
                                 max_diff_nG24_vs_nG64=v['max_d_nG'], max_diff_nG64_vs_quad=v['max_d_quad'],
                                 max_abs_z_monte_carlo=v['max_abs_z_mc'])
    a = load('partA.json')
    if a:
        out['A_random'] = dict(frames=a['frames'], stats=a['stats'], near_bound_count=a['near_bound_count'],
                               near_bound_max_quad=a['near_bound_max_quad'],
                               near_bound_max_nG96=a['near_bound_max_nG96'],
                               zones_max_quad=a['zones_max_quad'],
                               zones_min_ratio_symF_asymF_pdF=a['zones_min_ratio_symF_asymF_pdF'],
                               at_bound_frames=collections.Counter(
                                   '%s|%s|s2=%s' % (d['rule'], d['kind'], d['s'][1] == 1.0)
                                   for d in a['near_bound'] if d['ratio_quad'] > 1 - 1e-9))
    B = {}
    runs = []
    stopped = []
    for p in sorted(glob.glob(os.path.join(HERE, 'partB_*.json'))):
        d = json.load(open(p))
        B.update(d['best'])
        runs += d['runs']
        stopped.append((os.path.basename(p), d.get('stopped_early')))
    if B:
        mx = collections.defaultdict(float)
        for r in runs:
            mx[r['rule']] = max(mx[r['rule']], r['ratio_nG96'])
        out['B_adversarial'] = dict(optimised_frames=len(runs), max_ratio_per_rule=dict(mx),
                                    best_per_spectrum_rule={k: dict(s=v['s'], ratio=v['best_ratio_nG96'],
                                                                    K=v['best_K'], start=v['best_start'],
                                                                    E=v['extremal']['E'], Ep=v['extremal']['Ep'])
                                                            for k, v in B.items()},
                                    stopped_early=stopped)
    c = load('partC.json')
    if c:
        out['C_selection'] = dict(cases=c['cases'], summary=c['summary'], n_adversarial_sources=c['n_adversarial_sources'])
    t = load('replay_tight.json')
    if t:
        out['R_replay_track_inputs'] = dict(stats=t['replay']['stats'], recheckA_s3_0218=t['replay']['recheckA_s3_0218'])
        if 'tight_summary' in t:
            out['T_tight_selection'] = t['tight_summary']
    sa = load('sharp_asymF.json')
    if sa:
        out['S_asymF_sharp_off_diagonal'] = sa
    if B:
        split = collections.defaultdict(lambda: (-1, None))
        for r in runs:
            s1, s2, s3 = r['s']
            key = '%s|%s' % (r['rule'], 'inside(i)' if s1 < s2 + s3 else 'outside_or_boundary(i)')
            if r['ratio_nG96'] > split[key][0]:
                split[key] = (r['ratio_nG96'], r['s'], r['K'])
        out['B_adversarial']['max_by_rule_and_condition_i'] = dict(split)
        out['B_adversarial']['runs_above_1_plus_1e-12'] = [r for r in runs if r['ratio_nG96'] > 1 + 1e-12]
    out['verdict'] = dict(refuted=False,
                          summary='No frame exceeded any of the six one-input bounds in independent tests '
                                  '(8000 random frames, 1200 adversarial NM runs on the exact objective, replay of the '
                                  "track's 600 input frames); max ratio 1 + 1.2e-13 by adaptive quadrature. The proofs' "
                                  'selection succeeded in all 240 random cases outside T1..T6 (all six) and in all 112 '
                                  'tight cases (84 asymF/pdF/symF cases with every P-input frame exactly at its bound and '
                                  'union bound up to 0.999; 28 symH cases with copies of E).')
    out['notes'] = [
        "The track's selection test covered T1, T2, T4, T5 only; T3 (symF) and T6 (pdH) were added here (40 cases each, all succeeded).",
        "The track's maxima 0.80 (asymH) and 0.79 (pdH) are limited to its 4 spectra; independent search found 0.876 (asymH, part B, s=(1,0.5,0.45)), up to 0.892 (asymH) and 0.830 (pdH) among random perturbed extremal frames at spectra outside condition (i), and 0.806 (asymH and pdH) inside (i) at s=(1,1,0.5); all below 1.",
        "Attainment is not limited to s1 = s2: the asymF bound (s1-s2+s3)/s1 is attained exactly (closed-form two-outcome frame, south-cap bad set) whenever s2^2 <= s3(s1+s3), including inside (i), e.g. s=(1,0.7,0.45), (1,0.8,0.6) (sharp_asymF.json). The same frames give pdF ratios 0.985-0.996, so the T5 one-input bound is nearly tight for some s1 > s2 with large s3 (relevant to the track's open lead, not to K4).",
        "The track summary's 'about 450 adversarially optimized frames' is not supported by its files: test_bounds part B has 24 x 9 = 216 optimized frames, vertex_search 40 saved (pdF only), part C at most 12 cached, i.e. about 270.",
        "Replay of the track's 600 part-A input frames (track generator used only to regenerate inputs) with this folder's integrator: the s3 = 0.2181928628007632 frame (printed 1.0000015 / 1.00000027 by the meridian quadrature) evaluates to 0.9999999999999994-0.9999999999999997 by adaptive quadrature, i.e. exactly at the bound, confirming the track's explanation; the max over all 600 x 6 is 1 + 4.5e-14 (quad).",
        "Caps: relaxed frames K <= 7, genuine POVM frames N <= 8, adversarial K in {2,3,4,6}, 10 spectra, Nelder-Mead (adaptive) 5 starts per K; some random starts had empty bad sets and stayed at 0 (logged in partB_*.json)."]
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=float)
    print(json.dumps(out, indent=1, default=float)[:6000])


if __name__ == '__main__':
    main()
