#!/usr/bin/env python3
"""C3-logic audit of the two certificate checkers used by track B2 (read-only on track files).

1. Positive control through the exact call path of test_checker_mutations.py (unmutated certificates
   must be ACCEPTED there, otherwise '600/600 rejected' would be vacuous).
2. Re-run the 600 mutations (same seed, same mutation code, copied verbatim) and record the exception
   class + message each checker raises, to separate principled rejections (Fail/Bad) from crashes.
3. Targeted semantic mutants aimed at the soundness-critical conditions (sign of transfer exponent,
   PROP orientation, perp independence pair, perp j, edge-set matching, forward references, source /
   tag removal for B1's core matching, distinct-ray steps).
4. Pairing consistency: core_info[k].cert_file vs cert.source.core_index vs file name.

usage: audit_checkers.py   (run from anywhere; paths are absolute)
"""
import copy
import json
import os
import random
import sys
import traceback

B2DIR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/cegar4x11'
CERTIFY = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/certify'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, CERTIFY)
sys.path.insert(0, B2DIR)
import check_certificates as CK          # noqa: E402
import check_comb_independent as CI      # noqa: E402

assert os.path.dirname(os.path.abspath(CK.__file__)) == CERTIFY, CK.__file__
assert os.path.dirname(os.path.abspath(CI.__file__)) == B2DIR, CI.__file__

st = json.load(open(os.path.join(B2DIR, 'state_fresh.json')))
cdir = os.path.join(B2DIR, 'certificates')
certs = [json.load(open(os.path.join(cdir, i['cert_file']))) for i in st['core_info']]
cores = st['cores']
P = st['P']
TAG = st['tag']


def core_set(k):
    return {frozenset((tuple(u), tuple(v))) for u, v in cores[k]}


def run_b1(c):
    try:
        CK.check_certificate(c, {TAG: cores})
        return ('accepted', None, None)
    except Exception as ex:   # same broad catch as the mutation test
        return ('rejected', type(ex).__name__, str(ex))


def run_b2(c, k):
    try:
        CI.check(c, core_set(k), P)
        return ('accepted', None, None)
    except Exception as ex:
        return ('rejected', type(ex).__name__, str(ex))


report = {}

# ---------------------------------------------------------------- 1. positive control + pairing
pos = []
pairing = []
for k, c in enumerate(certs):
    pos.append({'core': k, 'B1': run_b1(c)[0], 'B2': run_b2(c, k)[0]})
    src = c.get('source', {})
    pairing.append({'core': k, 'file': st['core_info'][k]['cert_file'], 'src_tag': src.get('tag'),
                    'src_core_index': src.get('core_index'),
                    'consistent': src.get('tag') == TAG and src.get('core_index') == k
                    and st['core_info'][k]['cert_file'] == f'B2_core{k:03d}.json'})
report['positive_control'] = {'all_B1_accept': all(p['B1'] == 'accepted' for p in pos),
                              'all_B2_accept': all(p['B2'] == 'accepted' for p in pos), 'detail': pos}
report['pairing_all_consistent'] = all(p['consistent'] for p in pairing)
report['pairing'] = pairing
# distinct cores?  (two identical cores would make index pairing ambiguous but harmless)
report['distinct_cores'] = len({frozenset(core_set(k)) for k in range(len(cores))}) == len(cores)
# rules / contradictions used
rules, contra, indep = {}, {}, {}
for c in certs:
    for f in c['facts']:
        rules[f['rule']] = rules.get(f['rule'], 0) + 1
        if f['rule'] == 'perp':
            indep[f['indep']['kind']] = indep.get(f['indep']['kind'], 0) + 1
    contra[c['contradiction']['rule']] = contra.get(c['contradiction']['rule'], 0) + 1
report['rule_counts'] = rules
report['contradiction_counts'] = contra
report['perp_indep_kinds'] = indep
report['methods'] = sorted({c['method'] for c in certs})
report['distinct_rays_flags'] = sorted({bool(c['assumptions'].get('distinct_rays')) for c in certs})
report['assumptions'] = sorted({json.dumps(c['assumptions'], sort_keys=True) for c in certs})

# ---------------------------------------------------------------- 2. the 600 mutations, with reasons
rng = random.Random(2026)
verts = [(x, i) for x in range(P) for i in range(3)]
reasons = {'B1': {}, 'B2': {}}
crash_like = {'B1': [], 'B2': []}
principled = {'B1': 'Fail', 'B2': 'Bad'}
n_acc = 0
for t in range(600):                      # verbatim copy of test_checker_mutations.py's loop body
    k = rng.randrange(len(certs))
    c = copy.deepcopy(certs[k])
    derived = [f for f in c['facts'] if f['rule'] not in ('setting', 'edge')]
    edgef = [f for f in c['facts'] if f['rule'] == 'edge']
    kind = rng.choice(['exponent', 'vertex', 'edge', 'contradiction'])
    if kind == 'exponent' and derived:
        f = rng.choice(derived)
        key = 'm' if f['type'] == 'REL' else 'k'
        f[key] += rng.choice([-1, 1])
    elif kind == 'vertex' and derived:
        f = rng.choice(derived)
        key = rng.choice(['a', 'b'])
        f[key] = list(rng.choice([v for v in verts if tuple(v) != tuple(f[key])]))
    elif kind == 'edge' and edgef:
        f = rng.choice(edgef)
        E = {frozenset((tuple(u), tuple(v))) for u, v in c['edges']}
        non = [(u, v) for u in verts for v in verts if u[0] != v[0] and frozenset((u, v)) not in E]
        u, v = rng.choice(non)
        f['a'], f['b'] = list(u), list(v)
    else:
        kind = 'contradiction'
        ids = [f['id'] for f in c['facts']]
        cc = c['contradiction']
        if cc['rule'] == 'self_orthogonal':
            cc['fact'] = rng.choice([i for i in ids if i != cc['fact']])
        else:
            cc['rel'] = rng.choice([i for i in ids if i != cc['rel']])
    for name, res in (('B1', run_b1(c)), ('B2', run_b2(c, k))):
        if res[0] == 'accepted':
            n_acc += 1
            continue
        reasons[name][res[1]] = reasons[name].get(res[1], 0) + 1
        if res[1] != principled[name]:
            crash_like[name].append({'trial': t, 'kind': kind, 'exc': res[1], 'msg': res[2]})
report['mutations_600'] = {'accepted_total': n_acc, 'exception_classes': reasons,
                           'non_principled_rejections': {k: v for k, v in crash_like.items()}}

# ---------------------------------------------------------------- 3. targeted semantic mutants
targeted = []


def T(name, c, k, expect='rejected'):
    r1, r2 = run_b1(c), run_b2(c, k)
    targeted.append({'name': name, 'core': k, 'expect': expect, 'B1': r1[0], 'B1_why': r1[2],
                     'B2': r2[0], 'B2_why': r2[2],
                     'ok': (r1[0] == expect and r2[0] == expect)})


def facts_by_rule(c, rule):
    return [f for f in c['facts'] if f['rule'] == rule]


for k, c0 in enumerate(certs):
    byid = {f['id']: f for f in c0['facts']}
    # (a) transfer sign error: m := q + k_prop instead of q - k_prop (only when it changes m)
    for idx, f in enumerate(c0['facts']):
        if f['rule'] == 'transfer':
            p, r = byid[f['premises'][0]], byid[f['premises'][1]]
            if p['k'] != 0:
                c = copy.deepcopy(c0)
                g = c['facts'][idx]
                g['m'] = r['m'] + p['k'] if g['m'] == r['m'] - p['k'] else r['m'] - p['k']
                if g['m'] != f['m']:
                    T('transfer_sign_flip', c, k)
                break
    # (b) PROP orientation error: swap a,b of a derived PROP without negating k (k != 0)
    for idx, f in enumerate(c0['facts']):
        if f['type'] == 'PROP' and f['k'] != 0 and f['a'] != f['b']:
            c = copy.deepcopy(c0)
            g = c['facts'][idx]
            g['a'], g['b'] = g['b'], g['a']
            T('prop_swap_without_negating_k', c, k)
            c = copy.deepcopy(c0)
            g = c['facts'][idx]
            g['a'], g['b'], g['k'] = g['b'], g['a'], -g['k']
            # swapping AND negating is a semantically identical fact: may be accepted (B2 accepts
            # both orientations everywhere; B1's transfer requires PROP.a == conclusion.a).
            T('prop_swap_and_negate_k (equivalent fact)', c, k, expect='either')
            break
    # (c) perp: independence fact replaced by a REL fact on another pair; by a PROP fact
    for idx, f in enumerate(c0['facts']):
        if f['rule'] == 'perp':
            pair = {tuple(f['pair'][0]), tuple(f['pair'][1])}
            others = [g['id'] for g in c0['facts'][:idx] if g['type'] == 'REL'
                      and {tuple(g['a']), tuple(g['b'])} != pair]
            props = [g['id'] for g in c0['facts'][:idx] if g['type'] == 'PROP']
            if others:
                c = copy.deepcopy(c0)
                c['facts'][idx]['indep']['fact'] = others[0]
                T('perp_indep_wrong_pair', c, k)
            if props:
                c = copy.deepcopy(c0)
                c['facts'][idx]['indep']['fact'] = props[0]
                T('perp_indep_is_PROP', c, k)
            c = copy.deepcopy(c0)
            c['facts'][idx]['indep'] = {'kind': 'distinct_rays'}
            T('perp_indep_distinct_rays', c, k)
            c = copy.deepcopy(c0)
            c['facts'][idx]['j'] = f['j'] + 1
            T('perp_j_shift', c, k)
            c = copy.deepcopy(c0)
            c['facts'][idx]['pair'] = [f['pair'][0], f['pair'][0]]
            T('perp_pair_degenerate', c, k)
            # use future fact as independence witness
            later = [g['id'] for g in c0['facts'][idx + 1:] if g['type'] == 'REL']
            if later:
                c = copy.deepcopy(c0)
                c['facts'][idx]['indep']['fact'] = later[0]
                T('perp_indep_forward_reference', c, k)
            break
    # (d) edge set: add one extra edge (cert no longer equals the core); drop one edge
    c = copy.deepcopy(c0)
    E = {frozenset((tuple(u), tuple(v))) for u, v in c['edges']}
    extra = next((u, v) for u in verts for v in verts if u[0] < v[0] and frozenset((u, v)) not in E)
    c['edges'] = c['edges'] + [[list(extra[0]), list(extra[1])]]
    T('cert_edges_plus_one', c, k)
    c = copy.deepcopy(c0)
    c['edges'] = c['edges'][1:]
    T('cert_edges_minus_one', c, k)
    # (e) B1 core matching depends on 'source': drop source / change tag, edges plus one
    c = copy.deepcopy(c0)
    c['edges'] = c['edges'] + [[list(extra[0]), list(extra[1])]]
    del c['source']
    T('cert_edges_plus_one_and_no_source', c, k)
    c = copy.deepcopy(c0)
    c['edges'] = c['edges'] + [[list(extra[0]), list(extra[1])]]
    c['source']['tag'] = 'ZZ'
    T('cert_edges_plus_one_and_other_tag', c, k)
    c = copy.deepcopy(c0)
    c['source']['core_index'] = (k + 1) % len(cores)
    T('source_core_index_points_to_other_core', c, k)
    # (f) distinct-ray assumption flag set (cert otherwise unchanged)
    c = copy.deepcopy(c0)
    c['assumptions']['distinct_rays'] = True
    T('assumption_distinct_rays_true', c, k, expect='either')
    # (g) contradiction: self_orthogonal on a non-self REL / positivity on PROP(a,a)
    c = copy.deepcopy(c0)
    nonself = [g['id'] for g in c0['facts'] if g['type'] == 'REL' and g['a'] != g['b']]
    c['contradiction'] = {'rule': 'self_orthogonal', 'fact': nonself[0]}
    T('self_orth_on_nonself_rel', c, k)
    # (h) setting fact across settings / edge fact with m=1
    c = copy.deepcopy(c0)
    s = facts_by_rule(c, 'setting')
    if s:
        s[0]['b'] = [(s[0]['b'][0] + 1) % P, s[0]['b'][1]]
        T('setting_fact_across_settings', c, k)
    c = copy.deepcopy(c0)
    e = facts_by_rule(c, 'edge')
    e[0]['m'] = 1
    T('edge_fact_m1', c, k)
    # (i) premise referring to itself / later fact
    c = copy.deepcopy(c0)
    d = [g for g in c['facts'] if g['premises']]
    d[0]['premises'][0] = d[0]['id']
    T('premise_self_reference', c, k)
    # (j) type confusion: transfer whose PROP premise is replaced by a REL premise
    c = copy.deepcopy(c0)
    tr = facts_by_rule(c, 'transfer')
    if tr:
        rels = [g['id'] for g in c0['facts'] if g['type'] == 'REL' and g['id'] < tr[0]['id']]
        tr[0]['premises'][0] = rels[0]
        T('transfer_prop_premise_is_REL', c, k)
    # (k) eigen with k=0 premise impossible; eigen conclusion k=2
    for idx, f in enumerate(c0['facts']):
        if f['rule'] == 'eigen':
            c = copy.deepcopy(c0)
            c['facts'][idx]['k'] = 2
            T('eigen_conclusion_k2', c, k)
            break
    # (l) method switched to algebraic (B2 must reject, B1 must fail for lack of fields)
    c = copy.deepcopy(c0)
    c['method'] = 'algebraic'
    T('method_algebraic', c, k)
    # (m) wrong P
    c = copy.deepcopy(c0)
    c['P'] = 5
    T('P_changed_to_5', c, k, expect='either')

summ = {}
for t in targeted:
    s = summ.setdefault(t['name'], {'n': 0, 'B1_accepted': 0, 'B2_accepted': 0, 'expect': t['expect']})
    s['n'] += 1
    s['B1_accepted'] += t['B1'] == 'accepted'
    s['B2_accepted'] += t['B2'] == 'accepted'
report['targeted_summary'] = summ
report['targeted_unexpected'] = [t for t in targeted if t['expect'] != 'either' and not t['ok']]
json.dump(report, open(os.path.join(OUT, 'audit_checkers.json'), 'w'), indent=1)
print(json.dumps({k: report[k] for k in report if k not in ('pairing', 'positive_control')}, indent=1)[:6000])
print('positive control:', report['positive_control']['all_B1_accept'], report['positive_control']['all_B2_accept'])
print('pairing consistent:', report['pairing_all_consistent'])
