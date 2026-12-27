"""Rebuild the Stage 2A chart from raw data. No prior reports or site packages."""
import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

from assembly import assemble, M_TRIAL
from calculus import S, N, require

HERE = Path(__file__).resolve().parent
ANCHOR = '7814be41b10554efe953e9d32eaa068026c42f8afa437e995506c0b9f48bb4bd'
# Hypotheses of the final implication, in physical amplitude units.
ERRORS = dict(V='3.907e-22', U='2.788e-21', Vy='6.564e-21', Uy='9.981e-20')
LAUNCH = dict(M='1.168e-35', My='2.713e-32', U='1.111e-28', Uy='1.585e-25',
              L='6.978e-40', Ly='2.022e-37', V='1.546e-34', Vy='4.151e-31')
GAINS = dict(V='703.565', V_combined='354.247', U='15.599', Vy='14.146', Uy='6.741')


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def write(path, data):
    path.write_text(json.dumps(data, indent=2, sort_keys=True)+'\n')


def integers(row, size):
    require(len(row) == size and all(type(x) is int for x in row), 'integer row')


def validate(rays, fields):
    for name in ('nu', 'T', 'phi', 'rho'):
        integers(rays[name], 2)
        c, r = rays[name]
        require(0 <= r < c, 'strict positive scalar')
    c, r = rays['phi']
    require(S*F('4.421987477816175938007570') < c-r and
            c+r < S*F('4.421987477816175938007571'), 'printed phase interval')
    for name in ('q2', 'q4'):
        a, e = rays[name]
        integers(a, N+1)
        integers(e, 4)
        for x, cap in zip(e, ['4.489e-79', '3.138e-73', '3.949e-67', '5.915e-61'], strict=True):
            require(0 <= x < S*F(cap), name+' ray error')
    require(type(fields['denominator']) is int and fields['denominator'] == 3 << 164, 'scale')
    integers(fields['W'], 193)
    for name in ('L', 'M', 'U', 'V'):
        integers(fields['start'][name], 273)
    for name in ('U', 'V'):
        rows = fields['end'][name]
        require(len(rows) == 24, 'terminal time degree')
        for row in rows:
            require(0 < len(row) <= 273, 'terminal radius degree')
            integers(row, len(row))


def charge(chart, errors, combined):
    require(set(errors) == set(ERRORS), 'required error rows')
    total = F(chart['nominal'][1], S)
    for name in ERRORS:
        require(0 <= errors[name] <= F(ERRORS[name]), 'transport '+name)
        key = 'V_combined' if combined and name == 'V' else name
        total += errors[name]*F(chart['gains'][key], S)
    return total


def limits(chart):
    norm, proj = chart['norm_D'], chart['ell_D']
    require(0 < norm[0] <= norm[1] < S*(1+F('2.837e-20')), 'norm of D')
    require(proj[0] <= proj[1] and max(abs(c-S) for c in proj) < S*F('7.978e-30'),
            'anchor projection')
    require(chart['J_floor'] > S*F('.38'), 'positive chart floor')
    require(max(map(abs, chart['scalars']['500tau-257'])) < S*F('.430'), 'event time')
    require(0 <= chart['anchor_error'] < S*F('2.247e-18'), 'trial anchor')
    lo, hi = chart['nominal']
    require(S*F('6.092284682267244e-16') < lo <= hi < S*F('6.092284682267245e-16'),
            'nominal residual')
    require(len(chart['flipped_lower']) == 4 and min(chart['flipped_lower']) > S,
            'sign diagnostics')
    for kind, caps in [('launch', LAUNCH), ('gains', GAINS)]:
        require(set(chart[kind]) == set(caps), kind+' rows')
        for k, v in caps.items():
            require(0 <= chart[kind][k] < S*F(v), kind+' '+k)
    errors = {k:F(v) for k,v in ERRORS.items()}
    ordinary, combined = (charge(chart, errors, flag) for flag in (False, True))
    require(ordinary < F('6.103125e-16') < F('6.104e-16'), 'ordinary residual gate')
    require(combined < F('6.101761e-16') < F('6.1031240077168128e-16'), 'printed residual gate')
    return dict(ordinary_upper=str(ordinary), combined_upper=str(combined),
                ordinary_gate='6.103125e-16', combined_gate='6.101761e-16',
                terminal_hypotheses=ERRORS, terminal_units='unscaled physical amplitude')


def build(out, lin, jobs):
    out.mkdir(parents=True, exist_ok=False)
    require(jobs > 0 and digest(HERE/'anchor.json') == ANCHOR, 'jobs or anchor hash')
    data, reports = {}, {}
    for name, options, filename, key in (
        ('packets', ['--lin', str(lin)], 'data.json', 'data_sha256'),
        ('rays', ['--jobs', str(jobs)], 'rays.json', 'sha256'),
    ):
        dest = out/name
        subprocess.run([sys.executable, '-E', '-B', '-S', str(HERE/name/'build.py'),
                        '--out', str(dest), *options], check=True)
        reports[name] = json.loads((dest/'certificate.json').read_bytes())
        require(reports[name][key] == digest(dest/filename), name+' data identity')
        data[name] = json.loads((dest/filename).read_bytes())
    require(reports['rays']['export'] == 320 and reports['rays']['degree'] == N,
            'ray units or degree')
    validate(data['rays'], data['packets'])
    anchor = json.loads((HERE/'anchor.json').read_bytes())
    chart = assemble(data['rays'], data['packets'], anchor)
    summary = limits(chart)
    write(out/'chart.json', chart)
    paths = ('packets/certificate.json', 'rays/certificate.json', 'chart.json')
    source = ('packets/build.py', 'rays/build.py', 'calculus.py', 'assembly.py', 'verify.py')
    write(out/'certificate.json', dict(
        result='PASS_CHART_GIVEN_RT', trial_m=M_TRIAL, anchor_sha256=ANCHOR,
        chart_denominator=S, degree=N, source_sha256={p:digest(HERE/p) for p in source},
        evidence_sha256={p:digest(out/p) for p in paths},
        hypotheses=['RT existence, parities, gauge, weighted 2^-277 correction',
                    'regular optical identities, smooth first variation and signed half-return'],
        conditional_on_transport=summary, launch_caps=LAUNCH, gain_caps=GAINS))
    print('PASS_CHART_GIVEN_RT. With the stated transport hypotheses, both residual gates pass.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--lin', type=Path, default=HERE.parents[1]/'tmp/stage4-shape/lin')
    parser.add_argument('--jobs', type=int, default=1)
    build(**vars(parser.parse_args()))
