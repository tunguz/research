"""Optional downstream join to published reports. Never called by verify.py."""
import argparse
from fractions import Fraction as F
import json
from pathlib import Path

from verify import S, M_TRIAL, HERE, ANCHOR, ERRORS, digest, require, write, limits, charge

TRANSPORT = 'e943e0bf5be26b9456779ed293f4f6fb0ec9cbe75498b44b53670ca92304bfa1'
KEYS = {'M':'base', 'My':'base_y', 'L':'L_base', 'Ly':'L_base_y',
        'V':'L_tangent', 'Vy':'L_tangent_y', 'U':'tangent', 'Uy':'tangent_y'}


def join_packets(packets, transport, defects, chart):
    require(transport['grid'] == 1024 and transport['denominator'] == 2**212 and
            transport['order'] == ['V', 'U', 'V_eta', 'U_eta'] and
            transport['tangent_weight_denominator'] == 2**14, 'units or mesh')
    require(defects['scale'] == 10**70 and len(packets['packet_sha256']) == 129,
            'scale or packets')
    before = None
    for i,(p,t,d) in enumerate(zip(packets['packet_sha256'], transport['slabs'],
                                   defects['slabs'], strict=True)):
        require(t['i'] == d['i'] == i and t['strict_slack'] > 0, 'slab '+str(i))
        require(len(p) == 5 and p == d['hashes'] and before == d['previous_hashes'],
                'candidate or predecessor '+str(i))
        before = p
    for name in ('M', 'My', 'U', 'Uy'):
        bound = F(transport['launch_limits']['launch_'+KEYS[name]])
        require(F(chart['launch'][name], S) < bound, 'launch allowance '+name)
    for name, kind in [('L', 'base'), ('V', 'tangent')]:
        for end in ('', 'y'):
            k = name+end
            jump = F(defects['slabs'][0][kind]['jL'+end], defects['scale'])
            exact = F(packets['launch_abs_numerator'][k], packets['denominator'])
            require(exact <= F(chart['launch'][k], S) <= jump, 'first density jump '+k)
    return {k:F(z, transport['denominator']) for k,z in
            zip(ERRORS, transport['slabs'][-1]['unscaled'], strict=True)}


def compare(out, published):
    def read(root, name):
        return json.loads((root/(name+'.json')).read_bytes())

    receipt = read(out, 'certificate')
    for name, pin in receipt['evidence_sha256'].items():
        require(digest(out/name) == pin, 'changed new output '+name)
    require(receipt['anchor_sha256'] == ANCHOR and receipt['trial_m'] == M_TRIAL and
            receipt['chart_denominator'] == S, 'basis or scale')
    chart = read(out, 'chart')
    require(receipt['conditional_on_transport'] == limits(chart), 'changed limits')
    rays = read(out, 'rays/certificate')
    packets = read(out, 'packets/certificate')
    old = read(published, 'chart')
    normal = read(published, 'normalization')
    hashes = {'mode':packets['mode_sha256'], 'RT':rays['reference']}
    for i in (0,128):
        for k in range(-2,3):
            hashes[f'{k}/{i:03}'] = packets['packet_sha256'][i][k+2]
    require(hashes == old['input_sha256'] and M_TRIAL == old['trial_m']
            and normal['anchor_sha256'] == ANCHOR and old['rt_error_exponent'] == 277,
            'chart definitions')
    phase = read(published, 'phase')
    for name in ('nu','phi','T'):
        a,b = map(F,phase[name])
        z,r = rays['scalars'][name]
        require(max(a,F(z-r,S)) <= min(b,F(z+r,S)), 'disjoint phase '+name)
    checks = {'launch_'+suffix:chart['launch'][k] for k,suffix in KEYS.items()}
    checks.update({'gain_'+k.replace('y','_eta'):v for k,v in chart['gains'].items()})
    checks.update(D=chart['norm_D'][1], nominal=chart['nominal'][1], anchor=chart['anchor_error'],
                  abs_normalized_time=max(map(abs,chart['scalars']['500tau-257'])))
    margins = {k:F(old[k])-F(x,S) for k,x in checks.items()}
    margins['norm_up'] = F(normal['norm_up'])-F(chart['norm_D'][1],S)
    margins['projection_error_up'] = F(normal['projection_error_up'])-F(
        max(abs(x-S) for x in chart['ell_D']), S)
    require(len(margins) == 19 and min(margins.values()) > 0, 'published chart inequality')

    t = read(published, 'transport')
    require(TRANSPORT == digest(published/'transport.json') and
            t['defects_sha256'] == digest(published/'defects.json'), 'transport identity')
    errors = join_packets(packets, t, read(published,'defects'), chart)
    ordinary, combined = (charge(chart, errors, flag) for flag in (False, True))
    costs = {}
    for name, ceiling in zip(ERRORS, ['2.749e-19','4.348e-20','9.286e-20','6.728e-19'], strict=True):
        cost = errors[name]*F(chart['gains'][name], S)
        require(cost < F(ceiling), 'printed cost '+name)
        costs[name] = str(cost)
    require(ordinary < F('6.1031240077168128e-16') and combined < F('6.101760e-16'),
            'unrounded transport sum')
    files = ['chart', 'phase', 'normalization', 'defects', 'transport']
    write(out/'comparison.json', dict(
        status='PASS_JOIN_GIVEN_TRANSPORT', fresh_certificate=digest(out/'certificate.json'),
        published_sha256={name:digest(published/(name+'.json')) for name in files},
        candidates=645, strict_chart_margins={k:str(x) for k,x in margins.items()},
        terminal_unscaled={k:str(x) for k,x in errors.items()},
        added_costs=costs, ordinary_upper=str(ordinary), combined_upper=str(combined),
        scope='Checks the join only. The reported evolution error estimates are premises.'))
    print('PASS_JOIN_GIVEN_TRANSPORT. 19 strict ceilings, 645 inputs, 8 launch rows, 4 costs.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', required=True, type=Path, help='completed independent rebuild directory')
    p.add_argument('--published', type=Path, default=HERE.parent/'trial-independent')
    compare(**vars(p.parse_args()))
