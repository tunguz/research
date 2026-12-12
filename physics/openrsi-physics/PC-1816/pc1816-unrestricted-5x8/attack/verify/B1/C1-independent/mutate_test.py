"""Non-vacuity test for indep_certcheck.check: every mutation below must be rejected."""
import copy, json, random, sys
sys.path.insert(0, '.')
import indep_certcheck as IC
P4 = json.load(open('../../../../nonmax/results/cegar_P4B11_state.json'))['cores']
X4 = json.load(open('../../../exact/certify/exact_cegar_X4_state.json'))['cores']
D = '../../../exact/certify/certificates/'
rng = random.Random(7)
results = []

def run(name, cert, core):
    try:
        IC.check(cert, core)
        return True
    except Exception as e:
        return False

def muts(c):
    out = []
    if c['method'] == 'algebraic':
        ps = c['positivstellensatz']
        for j in rng.sample(range(len(ps['terms'])), min(3, len(ps['terms']))):
            m = copy.deepcopy(c); t = m['positivstellensatz']['terms'][j]
            from fractions import Fraction
            t['coef'] = str(Fraction(t['coef']) * 2 + 1); out.append(('coef', m))
            m = copy.deepcopy(c); t = m['positivstellensatz']['terms'][j]
            alt = {'d0': 'd1', 'd1': 'd2', 'd2': 'd0', 'm01': 'm02', 'm02': 'm12', 'm12': 'm01', 'det': 'd0',
                   'q0': 'q1', 'q1': 'q2', 'q2': 'q0', 'p0': 'p1', 'p1': 'p2', 'p2': 'p0'}
            t['atoms'] = [alt.get(a, 'sq3' if a != 'sq3' else 'sq5') for a in t['atoms']][:1] + t['atoms'][1:]
            out.append(('atom', m))
        m = copy.deepcopy(c); mu = m['positivstellensatz']['multipliers'][0]
        mu['poly'][0][1] = str(-int(mu['poly'][0][1].split('/')[0]) if '/' not in mu['poly'][0][1] else '-' + mu['poly'][0][1])
        out.append(('mult-sign', m))
        m = copy.deepcopy(c); mu = m['positivstellensatz']['multipliers'][0]
        mu['part'] = 'im' if mu['part'] == 're' else 're'; out.append(('mult-part', m))
        m = copy.deepcopy(c); m['mode'] = 'A' if c.get('mode', 'B') == 'B' else 'B'; out.append(('mode', m))
        m = copy.deepcopy(c); m['reference'] = (int(c['reference']) + 1) % 4; out.append(('ref', m))
        if c.get('phase_fix'):
            m = copy.deepcopy(c); m.pop('phase_fix'); out.append(('drop-phase-fix', m))
        # residual power
        m = copy.deepcopy(c); m['residuals'][0]['m'] += 1; out.append(('res-m', m))
        # expression power
        for s in m['expressions']:
            pass
        m = copy.deepcopy(c)
        for s in m['expressions']:
            if s['rule'] == 'PROPX':
                s['k'] += 1; break
        out.append(('propx-k', m))
        m = copy.deepcopy(c)
        for s in m['expressions']:
            if s['rule'] == 'CROSS':
                s['m'][0] += 1; break
        out.append(('cross-m', m))
    # fact-level mutations (both methods)
    m = copy.deepcopy(c)
    for f in m['facts']:
        if f['type'] == 'PROP':
            f['k'] += 1; break
    out.append(('prop-k', m))
    m = copy.deepcopy(c)
    for f in m['facts']:
        if f['rule'] == 'transfer':
            f['m'] += 1; break
    out.append(('transfer-m', m))
    m = copy.deepcopy(c)
    ed = [f for f in m['facts'] if f['rule'] == 'edge']
    f = ed[0]
    f['b'] = [f['b'][0], (f['b'][1] + 1) % 3]; out.append(('edge-endpoint', m))
    m = copy.deepcopy(c)
    for f in m['facts']:
        if f['type'] == 'PROP':
            f['indep'] = {'kind': 'rel', 'fact': f['premises'][0]}; break
    out.append(('indep-witness', m))
    if c['method'] == 'combinatorial':
        m = copy.deepcopy(c); m['contradiction']['rel'] = [f['id'] for f in c['facts'] if f['rule'] == 'edge'][0]
        out.append(('contra-rel', m))
    return out

tot = acc = 0
for tag, core_list in (('P4', P4), ('X4', X4)):
    import glob, os
    for fn in sorted(glob.glob(D + tag + '_core*.json')):
        c = json.load(open(fn)); idx = c['source']['core_index']
        assert run(fn, c, core_list[idx])
        # edge-set mismatch against saved core: drop one edge from the cert's edge list
        m = copy.deepcopy(c); m['edges'] = m['edges'][1:]
        lst = [('edges-vs-core', m)] + muts(c)
        for kind, m in lst:
            ok = run(fn, m, core_list[idx])
            tot += 1
            if ok:
                acc += 1
                print('ACCEPTED MUTATION', os.path.basename(fn), kind)
print('mutations', tot, 'wrongly accepted', acc)
