"""Check selected printed endpoints and file references using saved data and exact rationals."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REVIEW = ROOT / 'review'
AUDIT = REVIEW / 'chain-audit'
FLOW = REVIEW / 'escape-independent'
TEXT = {p.stem: p.read_text() for p in HERE.glob('*.tex')}


def require(condition, context):
    if not condition:
        raise ValueError(context)


def read(key):
    return json.loads((REVIEW / (key + '.json')).read_text())


def printed(part, *fragments):
    for token in fragments:
        require(token in TEXT[part], (part, token))


def references():
    source = '\n'.join(TEXT.values())
    keys = re.findall(r'\\label\{([^}]+)\}', source)
    # Each call to \illustrate defines a label and loads one TeX overlay and PDF.
    figures = re.findall(r'\\illustrate\{([a-z]+)\}', source)
    require(figures and keys.count('fig:#1') == 1, 'figure macro')
    keys.remove('fig:#1')
    for name in figures:
        keys.append('fig:' + name)
        overlay = HERE/'figures'/(name + '.tex')
        require(overlay.with_suffix('.pdf').is_file() and
                '{figures/' + name + '.pdf}' in overlay.read_text(), name)
    uses = re.findall(r'\\(?:eq|page)?ref\{([^}]+)\}', source)
    require(len(keys) == len(set(keys)) and set(uses) <= set(keys), 'equation and theorem labels')
    cites = re.findall(r'\\cite(?:\[[^\]]+\])?\{([^}]+)\}', source)
    bibliography = re.findall(r'\\bibitem\{([^}]+)\}', source)
    require({k for item in cites for k in item.split(',')} == set(bibliography), 'bibliography')
    roots = [ROOT, REVIEW, FLOW, AUDIT, ROOT / 'output/verification/inputs/rt',
             ROOT / 'plan/centre_cone/results']
    for key in set(re.findall(r'\\artifact\{([^}]+)\}', source)):
        # Archive-only entries, the historical identifier, and excluded legacy items.
        if key in {'READ-ME-FIRST.md', 'REFEREE.sha256', 's4-osc-incoming',
                   'bondi_stage4_osc_incoming.json.gz', '4c82e370b0a9ddbd33b2043fd07682d4af448a08'}:
            continue
        require(any((root / key).exists() for root in roots), key)
    print('Checked internal references, bibliography keys and companion paths.')


def log_bounds(x):
    # Positive atanh series with a geometric bound on the omitted tail.
    z = (x - 1) / (x + 1)
    require(0 < z < 1, x)
    s = 2 * sum(z ** (2*j + 1) / (2*j + 1) for j in range(60))
    return s, s + 2*z**121 / (121*(1-z*z))


def exponent_and_window():
    joins = read('chain-audit/joins')
    rt = read('rt-independent/certificate')
    require(rt['endpoint_weights'] == ['65/64','5/4'] and rt['uniqueness_radius'] == '2^-277'
            and rt['strict_joint_error_upper'] == '2^-284', 'joint norm')
    require(0 < Q(joins['rt']['joint_ratio']) < Q('.006693') < Q(1,128), 'joint correction')
    printed('echo', '2^{-277}', '<2^{-284}')
    true_t = list(map(Q, read('rt-independent/geometry/certificate')['T']))
    s = read('spectral-independent/certificate')['dominant']
    trial = read('trial-independent/certificate')
    require(0 < Q(trial['total_exact_upper_fraction']) <= Q(trial['total_up']) <=
            Q(s['residual']) < Q('6.104e-16'), 'trial')
    require(0 < Q(s['tangent']) < Q('1.85e-17') and
            0 < Q(joins['growing']['eta_error']) < Q('1.12e-15'), 'orientation')
    printed('spectrum', r'6.104\cdot10^{-16}', r'1.85\cdot10^{-17}', r'1.12\cdot10^{-15}')
    endpoints = re.findall(r'(?:T|\\mu)_[+-]&=([0-9]+\.[0-9]+)', TEXT['scope'])
    tl, th, ml, mh = map(Q, endpoints)
    require(tl <= true_t[0] < true_t[1] <= th and [ml, mh] == list(map(Q, s['mu'])), 'T and mu')
    printed('spectrum', *endpoints[2:])
    a, b = log_bounds(Q(2))
    lower = tl / (6*b + log_bounds(mh/64)[1])
    upper = th / (6*a + log_bounds(ml/64)[0])
    gamma = re.findall(r'\.373960716\d+', TEXT['paper'])
    require(len(gamma) == 3, 'abstract and exponent interval')
    gl, gh = map(Q, gamma[1:])
    sl, sh = map(Q, re.findall(r'\.373960716\d+', TEXT['scope']))
    require(gl < sl < lower < upper < sh < gh, 'strict exponent enclosure')
    require([gl, gh] == list(map(Q, joins['growing']['gamma'])), 'chain audit comparison')
    require(Q(gamma[0]) <= gl and gh < Q(gamma[0]) + Q('1e-15'), 'abstract')
    eta = Q('1.12e-15')
    for coeff, threshold, margin in [('3.11','.0003322','1.55e-9'), ('3.39','.0003624','2.93e-7')]:
        printed('paper', coeff + r'\cdot10^{-90}')
        printed('global', coeff + r'\cdot10^{-90}', threshold)
        p = Q(coeff) / 10**90
        require(Q(threshold) - (1+eta)*p*mh**43 > Q(margin), (coeff,43))
        require((1-eta)*ml**44 / 10**90 > Q('.0106') > Q(threshold), (coeff,44))
    print('Checked the joint correction, trial, line, logarithmic series and endpoint indices.')


def signed_bounds():
    rows = read('escape-independent/flow/paths')
    require(len(rows) == len({(r['tag'],r['group'],r['bin']) for r in rows}) == 400, 'paths')
    negative = [r for r in rows if r['tag'] == 'm']
    require(len(negative) == 112 and all(r['status']=='PASS' for r in rows), 'path counts')
    for r in negative:
        g = r['group']
        require(r['miss'] is None and 0 <= g < 14, ('negative strip', g))
        wave, u, lo, hi = map(Q, r['edge'])
        duration = Q(120 + 4*([320]*3 + [275]*2 + [230]*9)[g], 500)
        # Exact rational polynomial, without quantizing the eighth power.
        a = sum((-duration/8)**k / factorial(k) for k in range(12))
        require(0 < a < 1 and Q('.01055762') < lo <= hi < Q('.04865819')
                and 0 < u*hi < Q('.79316')*a**8 and 0 < wave < Q('.1087528'), (g, r['bin']))
    printed('global', '.01055762<R_w/R_c<.04865819', '<.79316', '<.1087528')
    joins = read('chain-audit/joins')['global_implications']
    cylinder = read('chain-audit/cylinder')
    require(Q(joins['mass_lower']) > Q('.02510') and
            Q(joins['mass_upper']) < 542124 and Q(cylinder['mass_upper']) < 542130, 'mass')
    require(Q(joins['cylinder_from_printed_parts']) <= Q('.009278093491704783663317')
            < Q(cylinder['cylinder']) <= Q('.00927819012059098'), 'cylinder')
    printed('positive', '.009278093491704783663317', '.00927819012059098', '<542124', '<542130')
    printed('paper', r'.02510\,p^\gamma < M_f/R_0 < 542130\,p^\gamma')
    print('Checked 112 negative cuts and the printed mass bounds against both saved calculations.')


if __name__ == '__main__':
    references()
    exponent_and_window()
    signed_bounds()
    print('PASS_SELECTED_MANUSCRIPT_CHECKS (saved inputs only)')
