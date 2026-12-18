"""Tables from the survey files (FLOATING POINT). Run: python3 hf_analyze.py SCRATCH/data OUT_TXT"""
import glob
import math
import pickle
import sys

import numpy as np

TIMES = ('sL', 'sR', 'dil', 'vol', 'rt', 'pass05', 'pass20')


def load(datadir):
    out = []
    for f in glob.glob(datadir + '/survey_K*.pkl'):
        d = pickle.load(open(f, 'rb'))
        out.append(d)
    out.sort(key=lambda d: d['meta']['K'])
    return out


def pct(x):
    return '%.1f' % (100*x)


def main():
    data = load(sys.argv[1])
    f = open(sys.argv[2], 'w')
    P = lambda *a: print(*a, file=f)
    P('# Comparison study: survey tables (FLOATING POINT)\n')
    P('Samples "out" are those with Theta > Theta_c(K) (outside the dip, Theta = radial-phase phase, f = 1/2);')
    P('"dip" the others. Zones along the shot: L = {r > 3} (left end), C = {|r| <= 3} (core), R = {r < -3} (right end).')
    P('A sample "passes" in a zone when calV >= -1e-6 max_zone|calV| at every grid point of the zone.\n')
    # ------------------------------------------------------------------ table 1: samples
    P('## Table 1. Samples per level')
    P('K | Theta_c | rays | samples ok (out / dip) | min samples out per ray | samples with r monotone (out) | dS > 0 (out)')
    for d in data:
        m = d['meta']
        allp = [(ray, p) for ray in d['rays'] for p in ray['pts'] if p['ok']]
        out = [p for _, p in allp if p['Theta'] > m['Tc']]
        dip = [p for _, p in allp if p['Theta'] <= m['Tc']]
        per = [sum(1 for p in ray['pts'] if p['ok'] and p['Theta'] > m['Tc']) for ray in d['rays']]
        P('%.10g | %.4f | %d | %d / %d | %d | %s %% | %s %%' % (
            m['K'], m['Tc'], len(d['rays']), len(out), len(dip), min(per),
            pct(np.mean([p['rmono'] for p in out])), pct(np.mean([p['dS'] > 0 for p in out]))))
    # ------------------------------------------------------------------ table 2: pointwise sign
    for zone_set, title in ((('C',), 'core |r| <= 3'), (('L', 'C', 'R'), 'whole shot')):
        P('\n## Table 2%s. Share of samples outside the dip on which calV >= 0 holds pointwise (%s)' % (
            'a' if len(zone_set) == 1 else 'b', title))
        P('K | ' + ' | '.join(TIMES))
        for d in data:
            m = d['meta']
            out = [p for ray in d['rays'] for p in ray['pts'] if p['ok'] and p['Theta'] > m['Tc']]
            cells = []
            for t in TIMES:
                ok = []
                for p in out:
                    z = p['z'].get(t)
                    if z is None:
                        continue
                    ok.append(all(z[zz][0] == 0 for zz in zone_set))
                n_inv = sum(1 for p in out if p['z'].get(t) is None)
                cells.append('%s%s' % (pct(np.mean(ok)) if ok else '-', ' (%d inv.)' % n_inv if n_inv else ''))
            P('%.10g | ' % m['K'] + ' | '.join(cells))
    # ------------------------------------------------------------------ table 3: size of the failure in the core
    P('\n## Table 3. Core failures outside the dip: median and max over samples of the negative share of the core '
      '(fraction of grid points), and of min(calV)/max(calV) in the core')
    P('K | ' + ' | '.join(TIMES))
    for d in data:
        m = d['meta']
        out = [p for ray in d['rays'] for p in ray['pts'] if p['ok'] and p['Theta'] > m['Tc']]
        cells = []
        for t in TIMES:
            fr, ra = [], []
            for p in out:
                z = p['z'].get(t)
                if z is None:
                    continue
                c = z['C']
                fr.append(c[0])
                ra.append(c[1]/c[2] if c[2] > 0 else -np.inf)
            if fr:
                cells.append('%.2f/%.2f; %.2g' % (np.median(fr), np.max(fr), np.min(ra)))
            else:
                cells.append('-')
        P('%.10g | ' % m['K'] + ' | '.join(cells))
    # ------------------------------------------------------------------ table 4: by depth
    P('\n## Table 4. Pass rate in the core by position on the ray (all levels pooled, outside the dip)')
    bins = [(0.1, 0.3), (0.3, 0.6), (0.6, 0.9), (0.9, 0.99), (0.99, 0.9999), (0.9999, 1.0)]
    P('rho/R | samples | ' + ' | '.join(TIMES))
    for a, b in bins:
        sel = [p for d in data for ray in d['rays'] for p in ray['pts']
               if p['ok'] and p['Theta'] > d['meta']['Tc'] and a <= p['rr'] < b]
        cells = []
        for t in TIMES:
            ok = [p['z'][t]['C'][0] == 0 for p in sel if p['z'].get(t) is not None]
            cells.append(pct(np.mean(ok)) if ok else '-')
        P('[%g, %g) | %d | ' % (a, b, len(sel)) + ' | '.join(cells))
    # dip
    sel = [p for d in data for ray in d['rays'] for p in ray['pts'] if p['ok'] and p['Theta'] <= d['meta']['Tc']]
    cells = []
    for t in TIMES:
        ok = [p['z'][t]['C'][0] == 0 for p in sel if p['z'].get(t) is not None]
        cells.append(pct(np.mean(ok)) if ok else '-')
    P('dip | %d | ' % len(sel) + ' | '.join(cells))
    # ------------------------------------------------------------------ table 5: boundary terms
    P('\n## Table 5. Boundary terms outside the dip: share of samples with the boundary coefficient of the right sign '
      '(>= 0, i.e. it does not increase lambda), and the median of |Y(S)|^2 / int Y^2 for the eigenfunctions')
    P('K | ' + ' | '.join(TIMES) + ' | median Y(S)^2/|Y|^2')
    for d in data:
        m = d['meta']
        out = [p for ray in d['rays'] for p in ray['pts'] if p['ok'] and p['Theta'] > m['Tc']]
        cells = []
        for t in TIMES:
            v = [p['bd'][t] >= 0 for p in out if t in p['bd']]
            cells.append(pct(np.mean(v)) if v else '-')
        ys = [q['YS2'] for p in out for q in p['eig'].values()]
        P('%.10g | ' % m['K'] + ' | '.join(cells) + ' | %.1e' % np.median(ys))
    # ------------------------------------------------------------------ table 6: Hellmann-Feynman
    P('\n## Table 6. Hellmann-Feynman: consistency and sign (eigenvalues next to 0, samples outside the dip)')
    P('K | eigenvalues | max rel. diff HF(sL) vs HF(dil) | max rel. diff HF vs finite differences (n) | '
      'share with d lambda_n/d rho < 0 | sign(lambda_n) = sign(n + 1 - Theta)')
    for d in data:
        m = d['meta']
        out = [p for ray in d['rays'] for p in ray['pts'] if p['ok'] and p['Theta'] > m['Tc']]
        rd, rf, neg, sg, nn, nf = [], [], [], [], 0, 0
        for p in out:
            for n, q in p['eig'].items():
                nn += 1
                a, b = q['hf']['sL'][0], q['hf']['dil'][0]
                rd.append(abs(a - b)/max(abs(a), 1e-300))
                if np.isfinite(q['fd']):
                    nf += 1
                    rf.append(abs(a - q['fd'])/max(abs(q['fd']), 1e-300))
                neg.append(a < 0)
                sg.append(np.sign(q['lam']) == np.sign(n + 1 - p['Theta']))
        P('%.10g | %d | %.1e | %.1e (%d) | %s %% | %s %%' % (m['K'], nn, np.max(rd), np.max(rf), nf,
                                                          pct(np.mean(neg)), pct(np.mean(sg))))
    # ------------------------------------------------------------------ table 7: weighted negativity
    P('\n## Table 7. Weighted failure (eigenfunctions next to 0, outside the dip): median / max over samples of '
      'int calV^- Y^2 / int calV^+ Y^2, with calV at lambda = 0')
    P('K | ' + ' | '.join(TIMES))
    for d in data:
        m = d['meta']
        out = [p for ray in d['rays'] for p in ray['pts'] if p['ok'] and p['Theta'] > m['Tc']]
        cells = []
        for t in TIMES:
            v = [q['mass'][t][1] for p in out for q in p['eig'].values() if t in q['mass']]
            cells.append('%.1e / %.1e' % (np.median(v), np.max(v)) if v else '-')
        P('%.10g | ' % m['K'] + ' | '.join(cells))
    P('\n## Table 8. Mass of Y_n^2 on the set {calV < 0} (median / max), and the shot\'s own lambda = 0 mode for sL')
    P('K | ' + ' | '.join(TIMES) + ' | own mode, sL: median / max | own mode: share of samples with J > 0')
    for d in data:
        m = d['meta']
        out = [p for ray in d['rays'] for p in ray['pts'] if p['ok'] and p['Theta'] > m['Tc']]
        cells = []
        for t in TIMES:
            v = [q['mass'][t][0] for p in out for q in p['eig'].values() if t in q['mass']]
            cells.append('%.1e / %.1e' % (np.median(v), np.max(v)) if v else '-')
        ow = [p['own'][3] for p in out if p.get('own')]
        jp = [p['own'][0] + p['own'][1] > 0 for p in out if p.get('own')]
        P('%.10g | ' % m['K'] + ' | '.join(cells) + ' | %.1e / %.1e | %s %%' % (np.median(ow), np.max(ow),
                                                                              pct(np.mean(jp))))
    # ------------------------------------------------------------------ table 9: where the core failures are
    P('\n## Table 9. Where calV is most negative in the core (outside the dip): r at that point, quartiles')
    P('K | ' + ' | '.join(TIMES))
    for d in data:
        m = d['meta']
        out = [p for ray in d['rays'] for p in ray['pts'] if p['ok'] and p['Theta'] > m['Tc']]
        cells = []
        for t in TIMES:
            v = [p['z'][t]['C'][5] for p in out if p['z'].get(t) is not None and p['z'][t]['C'][0] > 0]
            cells.append('%.2f %.2f %.2f' % tuple(np.percentile(v, [25, 50, 75])) if v else '-')
        P('%.10g | ' % m['K'] + ' | '.join(cells))
    f.close()


if __name__ == '__main__':
    main()
