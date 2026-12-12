import json, copy, sys
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/B1/C2-logic')
import sympy_check as S
base = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/certify/certificates/'
res = []
for k in (1, 19, 23):
    cert = json.load(open(base + 'P4_core%03d.json' % k))
    muts = []
    c = copy.deepcopy(cert); c['positivstellensatz']['terms'][0]['coef'] = str(int(c['positivstellensatz']['terms'][0]['coef'].split('/')[0]) + 1) if '/' not in c['positivstellensatz']['terms'][0]['coef'] else '7'; muts.append(('term', c))
    c = copy.deepcopy(cert); i = [j for j, s in enumerate(c['expressions']) if s['rule'] != 'REF'][-1]; kk = [q for q in range(3) if c['expressions'][i]['expr'][q]][0]; c['expressions'][i]['expr'][kk][0][1] = '12345'; muts.append(('expr', c))
    c = copy.deepcopy(cert); c['residuals'][0]['poly'][-1][1] = '999'; muts.append(('resid', c))
    c = copy.deepcopy(cert); c['mode'] = 'A' if c.get('mode', 'B') == 'B' else 'B'; muts.append(('mode', c))
    for name, c in muts:
        try:
            S.POWC.clear(); S.check(c); res.append((k, name, 'ACCEPTED'))
        except AssertionError as ex:
            res.append((k, name, 'rejected'))
        except Exception as ex:
            res.append((k, name, 'error ' + type(ex).__name__))
    S.POWC.clear(); res.append((k, 'original', S.check(cert)))
print(res)
