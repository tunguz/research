#!/usr/bin/env python3
"""C3: broader mutation / negative-control campaign against THREE checkers:
   B1  = attack/exact/certify/check_certificates.py   (object under test, imported read-only)
   B2  = attack/exact/cegar4x11/check_comb_independent.py (object under test, imported read-only)
   C3  = c3_check.py (this folder; written from scratch; sound by the derivation in its docstring)

Own generator (seed differs from the track's 2026) and many more mutation classes than the track's four.
For each mutant every checker's verdict is recorded.  Discrepancy classes:
   accepted by B1 or B2 but rejected by C3  -> inspected: possible unsoundness (or C3 over-strict)
   accepted by C3 but rejected by B1/B2     -> over-strictness of B1/B2 (harmless for soundness)

usage: c3_mutations.py STATE_JSON CERT_DIR [--trials 3000] [--seed 99] [--json OUT]
"""
import copy
import json
import os
import random
import sys
import traceback

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))   # pc1816-unrestricted-5x8
sys.path.insert(0, HERE)
import c3_check as C3  # noqa: E402

sys.path.insert(1, os.path.join(ROOT, 'attack', 'exact', 'certify'))
sys.path.insert(2, os.path.join(ROOT, 'attack', 'exact', 'cegar4x11'))
import check_certificates as B1  # noqa: E402
import check_comb_independent as B2  # noqa: E402

KINDS = ['exp_derived', 'exp_base', 'vertex_any', 'edge_nonedge', 'contra_repoint', 'premise_repoint',
         'indep_repoint', 'pair_or_j', 'orient_flip', 'sign_flip', 'type_flip', 'delete_fact',
         'swap_adjacent', 'drop_edge', 'add_edge', 'distinct_flag', 'contra_rule_swap', 'P_change',
         'dup_id', 'premise_forward', 'rule_relabel']


def mutate(rng, cert, P, kind):
    c = copy.deepcopy(cert)
    facts = c['facts']
    verts = [[x, i] for x in range(P) for i in range(3)]
    ids = [f['id'] for f in facts]
    pos = {f['id']: n for n, f in enumerate(facts)}
    derived = [f for f in facts if f['premises']]
    base = [f for f in facts if not f['premises']]
    E = {frozenset((tuple(u), tuple(v))) for u, v in c['edges']}
    if kind == 'exp_derived':
        f = rng.choice(derived)
        key = 'm' if f['type'] == 'REL' else 'k'
        f[key] += rng.choice([-2, -1, 1, 2])
    elif kind == 'exp_base':
        f = rng.choice(base)
        f['m'] += rng.choice([-1, 1])
    elif kind == 'vertex_any':
        f = rng.choice(facts)
        key = rng.choice(['a', 'b'])
        f[key] = rng.choice([v for v in verts if v != list(f[key])])
    elif kind == 'edge_nonedge':
        f = rng.choice([g for g in facts if g['rule'] == 'edge'])
        non = [(u, v) for u in verts for v in verts if u[0] < v[0] and frozenset((tuple(u), tuple(v))) not in E]
        u, v = rng.choice(non)
        f['a'], f['b'] = list(u), list(v)
    elif kind == 'contra_repoint':
        cc = c['contradiction']
        fld = 'fact' if cc['rule'] == 'self_orthogonal' else rng.choice(['prop', 'rel'])
        cc[fld] = rng.choice([i for i in ids if i != cc[fld]])
    elif kind == 'premise_repoint':
        f = rng.choice(derived)
        n = rng.randrange(len(f['premises']))
        earlier = [g['id'] for g in facts[:pos[f['id']]] if g['id'] != f['premises'][n]]
        f['premises'][n] = rng.choice(earlier)
    elif kind == 'indep_repoint':
        perps = [g for g in facts if 'indep' in g]
        if not perps:
            return None
        f = rng.choice(perps)
        earlier = [g['id'] for g in facts[:pos[f['id']]] if g['type'] == 'REL' and g['id'] != f['indep']['fact']]
        f['indep']['fact'] = rng.choice(earlier)
    elif kind == 'pair_or_j':
        perps = [g for g in facts if 'indep' in g]
        if not perps:
            return None
        f = rng.choice(perps)
        if rng.random() < 0.5:
            f['j'] += rng.choice([-1, 1])
        else:
            f['pair'] = [f['pair'][1], f['pair'][0]]
    elif kind == 'orient_flip':
        props = [g for g in facts if g['type'] == 'PROP' and g['a'] != g['b']]
        if not props:
            return None
        f = rng.choice(props)
        f['a'], f['b'] = f['b'], f['a']
    elif kind == 'sign_flip':
        cand = [g for g in derived if (g['type'] == 'PROP' and g['k'] != 0) or (g['type'] == 'REL' and g['m'] != 0)]
        if not cand:
            return None
        f = rng.choice(cand)
        key = 'm' if f['type'] == 'REL' else 'k'
        f[key] = -f[key]
    elif kind == 'type_flip':
        f = rng.choice(derived)
        if f['type'] == 'REL':
            f['type'], f['k'] = 'PROP', f.pop('m')
        else:
            f['type'], f['m'] = 'REL', f.pop('k')
    elif kind == 'delete_fact':
        n = rng.randrange(len(facts))
        del facts[n]
    elif kind == 'swap_adjacent':
        n = rng.randrange(len(facts) - 1)
        facts[n], facts[n + 1] = facts[n + 1], facts[n]
    elif kind == 'drop_edge':
        n = rng.randrange(len(c['edges']))
        del c['edges'][n]
    elif kind == 'add_edge':
        non = [(u, v) for u in verts for v in verts if u[0] < v[0] and frozenset((tuple(u), tuple(v))) not in E]
        u, v = rng.choice(non)
        c['edges'].append([list(u), list(v)])
    elif kind == 'distinct_flag':
        perps = [g for g in facts if 'indep' in g and g['j'] == 0]
        if not perps:
            return None
        f = rng.choice(perps)
        c['assumptions']['distinct_rays'] = True
        f['indep'] = {'kind': 'distinct_rays'}
    elif kind == 'contra_rule_swap':
        cc = c['contradiction']
        if cc['rule'] == 'self_orthogonal':
            props = [g['id'] for g in facts if g['type'] == 'PROP']
            if not props:
                return None
            c['contradiction'] = {'rule': 'positivity', 'prop': rng.choice(props), 'rel': cc['fact']}
        else:
            c['contradiction'] = {'rule': 'self_orthogonal', 'fact': cc['rel']}
    elif kind == 'P_change':
        c['P'] = rng.choice([3, 5])
    elif kind == 'dup_id':
        n = rng.randrange(1, len(facts))
        facts[n]['id'] = facts[n - 1]['id']
    elif kind == 'premise_forward':
        f = rng.choice(derived)
        later = [g['id'] for g in facts[pos[f['id']]:]]
        f['premises'][rng.randrange(len(f['premises']))] = rng.choice(later)
    elif kind == 'rule_relabel':
        f = rng.choice(derived)
        f['rule'] = rng.choice([r for r in ('transfer', 'chain', 'eigen', 'perp') if r != f['rule']])
    return c


def verdicts(c, k, st, P):
    out = {}
    try:
        B1.check_certificate(c, {st['tag']: st['cores']})
        out['B1'] = 'accept'
    except Exception as ex:   # noqa: BLE001
        out['B1'] = 'reject:' + type(ex).__name__
    try:
        B2.check(c, {frozenset((tuple(u), tuple(v))) for u, v in st['cores'][k]}, P)
        out['B2'] = 'accept'
    except Exception as ex:   # noqa: BLE001
        out['B2'] = 'reject:' + type(ex).__name__
    try:
        C3.check_cert(c, C3.load_core(st['cores'][k], P), P)
        out['C3'] = 'accept'
    except Exception as ex:   # noqa: BLE001
        out['C3'] = 'reject:' + type(ex).__name__
    return out


def main(argv):
    st = json.load(open(argv[0]))
    cdir = argv[1]
    trials = int(argv[argv.index('--trials') + 1]) if '--trials' in argv else 3000
    seed = int(argv[argv.index('--seed') + 1]) if '--seed' in argv else 99
    outp = argv[argv.index('--json') + 1] if '--json' in argv else None
    P = st['P']
    certs = [json.load(open(os.path.join(cdir, i['cert_file']))) for i in st['core_info']]
    # unmutated baseline
    base = [verdicts(c, k, st, P) for k, c in enumerate(certs)]
    assert all(v == {'B1': 'accept', 'B2': 'accept', 'C3': 'accept'} for v in base), base
    rng = random.Random(seed)
    stats = {}
    interesting = []
    for t in range(trials):
        kind = KINDS[t % len(KINDS)]
        k = rng.randrange(len(certs))
        c = mutate(rng, certs[k], P, kind)
        s = stats.setdefault(kind, {'trials': 0, 'skipped': 0, 'identical': 0, 'B1_accept': 0, 'B2_accept': 0,
                                    'C3_accept': 0})
        if c is None:
            s['skipped'] += 1
            continue
        if c == certs[k]:
            s['identical'] += 1
            continue
        s['trials'] += 1
        v = verdicts(c, k, st, P)
        for nm in ('B1', 'B2', 'C3'):
            s[nm + '_accept'] += v[nm] == 'accept'
        if any(x == 'accept' for x in v.values()):
            rec = {'trial': t, 'kind': kind, 'core': k, **v}
            if v['C3'] != 'accept':
                rec['ALERT'] = 'accepted by a track checker but rejected by C3'
                rec['mutant'] = c
            interesting.append(rec)
    alerts = [r for r in interesting if 'ALERT' in r]
    summ = {'seed': seed, 'trials': trials, 'stats': stats,
            'n_mutants_accepted_by_someone': len(interesting), 'n_alerts': len(alerts)}
    print(json.dumps(summ, indent=1))
    for r in interesting[:60]:
        rr = {kk: vv for kk, vv in r.items() if kk != 'mutant'}
        print(json.dumps(rr))
    if outp:
        json.dump({'summary': summ, 'accepted_by_someone': interesting}, open(outp, 'w'), indent=1)


if __name__ == '__main__':
    main(sys.argv[1:])
