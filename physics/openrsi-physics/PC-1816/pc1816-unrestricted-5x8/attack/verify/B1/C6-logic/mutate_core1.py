#!/usr/bin/env python3
"""Targeted mutations of certificates/P4_core001.json; each must be rejected by check_certificates.py
(imported read-only).  Also checks the unmodified certificate passes and the edge-matching against
the saved core is actually enforced."""
import copy
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
CERTDIR = os.path.join(HERE, '../../../exact/certify')
sys.path.insert(0, CERTDIR)
import check_certificates as CC  # noqa: E402

cert0 = json.load(open(os.path.join(CERTDIR, 'certificates/P4_core001.json')))
cores = {'P4': json.load(open(os.path.join(HERE, '../../../../nonmax/results/cegar_P4B11_state.json')))['cores']}


def run(c, with_cores=True):
    CC._POW.clear()
    try:
        CC.check_certificate(c, cores if with_cores else None)
        return 'OK'
    except (CC.Fail, KeyError, ValueError, TypeError, IndexError) as ex:
        return f'FAIL: {ex}'


def fact(c, fid):
    return next(f for f in c['facts'] if f['id'] == fid)


def expr(c, v):
    return next(s for s in c['expressions'] if tuple(s['v']) == tuple(v))


muts = []


def mut(name):
    def deco(fn):
        muts.append((name, fn))
        return fn
    return deco


@mut('flip sign of multiplier on Re r0')
def _(c): c['positivstellensatz']['multipliers'][0]['poly'][0][1] = '-1'
@mut('flip sign of multiplier on Re r2')
def _(c): c['positivstellensatz']['multipliers'][2]['poly'][0][1] = '-1'
@mut('drop multiplier on Im r0')
def _(c): del c['positivstellensatz']['multipliers'][1]
@mut('term coefficient 1 -> 2 (d1 det)')
def _(c): c['positivstellensatz']['terms'][2]['coef'] = '2'
@mut('drop term m01*sq6')
def _(c): del c['positivstellensatz']['terms'][0]
@mut('replace d0*d2*sq3 by d0*d2*sq7')
def _(c): c['positivstellensatz']['terms'][8]['atoms'] = ['d0', 'd2', 'sq7']
@mut('negative coefficient')
def _(c): c['positivstellensatz']['terms'][3]['coef'] = '-1'
@mut('residual 2: forget removed det')
def _(c): c['residuals'][2]['removed'] = []
@mut('residual 2: point at edge (0,2)-(1,0) instead')
def _(c): c['residuals'][2]['rel'] = 12
@mut('residual 0: sign flip of one coefficient')
def _(c): c['residuals'][0]['poly'][0][1] = '1'
@mut('CROSS (0,2): swap the two sources (sign flip of V02)')
def _(c):
    s = expr(c, (0, 2)); s['rels'] = s['rels'][::-1]; s['w'] = s['w'][::-1]; s['m'] = s['m'][::-1]
@mut('CROSS (1,1): wrong exponent m (1,1)')
def _(c): expr(c, (1, 1))['m'] = [1, 1]
@mut('PROPX (2,2): k = +1 instead of -1')
def _(c): expr(c, (2, 2))['k'] = 1
@mut('mode A instead of B')
def _(c): c['mode'] = 'A'
@mut('reference setting 2 instead of 3')
def _(c): c['reference'] = 2
@mut('perp fact 22: k = +1')
def _(c): fact(c, 22)['k'] = 1
@mut('perp fact 25: independence via unrelated fact 12')
def _(c): fact(c, 25)['indep'] = {'kind': 'rel', 'fact': 12}
@mut('perp fact 25: distinct-ray independence without assumption')
def _(c): fact(c, 25)['indep'] = {'kind': 'distinct_rays'}
@mut('transfer fact 39: m = 1')
def _(c): fact(c, 39)['m'] = 1
@mut('remove edge (0,2)-(2,2) from the certificate edge list')
def _(c): c['edges'] = [e for e in c['edges'] if e != [[0, 2], [2, 2]]]
@mut('replace edge (0,2)-(2,2) by (0,1)-(2,2) in the certificate edge list')
def _(c): c['edges'] = [e if e != [[0, 2], [2, 2]] else [[0, 1], [2, 2]] for e in c['edges']]
@mut('add an extra edge (0,0)-(1,0) (no longer equals the saved core)')
def _(c): c['edges'].append([[0, 0], [1, 0]])
@mut('source index 3 (different saved core)')
def _(c): c['source']['core_index'] = 3
@mut('drop the strictly positive term d1*det only (others remain)')
def _(c): c['positivstellensatz']['terms'] = [t for t in c['positivstellensatz']['terms'] if t['atoms'] != ['d1', 'det']]


if __name__ == '__main__':
    base = run(copy.deepcopy(cert0))
    print('unmodified certificate:', base)
    bad = 0
    for name, fn in muts:
        c = copy.deepcopy(cert0)
        fn(c)
        st = run(c)
        ok = st.startswith('FAIL')
        bad += not ok
        print(f'{"rejected" if ok else "ACCEPTED (!)"}: {name}: {st}')
    # edge removal without --cores: the 'edge' fact 13 must still fail
    c = copy.deepcopy(cert0)
    c['edges'] = [e for e in c['edges'] if e != [[0, 2], [2, 2]]]
    st = run(c, with_cores=False)
    print('edge (0,2)-(2,2) removed, no --cores:', st)
    bad += not st.startswith('FAIL')
    print(f'{len(muts) + 1} mutations, {bad} wrongly accepted')
