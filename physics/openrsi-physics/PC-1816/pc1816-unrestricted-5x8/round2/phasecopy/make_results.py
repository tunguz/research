#!/usr/bin/env python3
"""Compile results.json (per-class table) from data/ and certs/, running the
standalone exact verifier on every certificate file."""
import glob
import json
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
FAM = os.path.join(HERE, '..', '..', 'attack', 'povm', 'families', 'data')


def main():
    classes = json.load(open(os.path.join(HERE, 'data', 'z6c_classes.json')))
    scan = {}
    for p in (0, 1):
        for l in open(os.path.join(HERE, 'data', 'scan_%d.jsonl' % p)):
            r = json.loads(l)
            scan[r['class']] = r
    # rescans (classes whose first W verdict was revised)
    for f in glob.glob(os.path.join(HERE, 'data', 'rescan_*.json')):
        r = json.load(open(f))
        scan[r['class']].update(r)
    # exact verification of all certificate files (standalone verifier, system python3)
    sys.path.insert(0, HERE)
    import verify_certs as VC
    seeds = json.load(open(VC.SEEDS))
    ver = {}
    for f in sorted(glob.glob(os.path.join(HERE, 'certs', '*.json'))):
        try:
            kind, ok, what = VC.verify_file(f, seeds)
        except (AssertionError, KeyError) as e:
            kind, ok, what = '?', False, 'error %r' % e
        ver[os.path.basename(f)] = {'kind': kind, 'ok': ok, 'statement': what}
    # round-one records of equivalent configurations
    r1 = {}
    for f in glob.glob(os.path.join(FAM, '*.jsonl')):
        for l in open(f):
            try:
                r = json.loads(l)
            except Exception:
                continue
            if 'name' in r:
                r1.setdefault(r['name'], []).append({k: r.get(k) for k in ('verdict', 'unexcludable_words', 'unexcludable_at_I',
                                                                         'povm_lp', 'povm_lp_complete', 'povm_int_upper',
                                                                         'best_lb', 'complete', 'lp')})
    rows = []
    for c in classes:
        k = c['class']
        s = scan.get(k, {})
        tag = 'c%03d' % k if k != 161 else 'target'
        row = {'class': k, 'rep': c['rep'], 'members': c['members'], 'n_members': c['n_members'], 'm': c['m'],
               'T(m)': 44 // c['m'] if c['m'] else None,
               'new': not c['evaluated_monomial_equiv'] and not c['evaluated_unitary_equiv'],
               'equiv_evaluated_monomial': [e['name'] for e in c['evaluated_monomial_equiv']],
               'equiv_evaluated_unitary': [e['name'] for e in c['evaluated_unitary_equiv']],
               'unexcludable_at_I_numerical': s.get('unexcludable_at_I'),
               'W_numerical': 'contains I/3' if s.get('alive_at_I') else s.get('W_cut', {}).get('W'),
               'W_max_lambda_min_numerical': s.get('W_cut', {}).get('tmax')}
        wx = os.path.join(HERE, 'data', 'wext_%s.json' % tag)
        if os.path.exists(wx):
            w = json.load(open(wx))
            row['W_extent_numerical'] = {'W': w.get('W'), 'max_support_GellMann': w.get('max_support'),
                                         'singleton_I3': w.get('W_is_singleton_I3'),
                                         'max_lambda_min': w.get('lmin', {}).get('tmax')}
        certs = {}
        for name in ver:
            base = name[:-5]
            if base in ('dead_c%03d' % k, 'wempty_c%03d' % k, 'pairsI_%s' % tag, 'pointsG_%s' % tag, 'pairsW_%s' % tag) \
                    or base.startswith('pointsG_%s_' % tag) or base.startswith('sclique_%s_' % tag):
                certs[name] = ver[name]
        row['exact_certificates'] = certs
        r1recs = {}
        for n in row['equiv_evaluated_monomial'] + row['equiv_evaluated_unitary']:
            if n in r1:
                r1recs[n] = r1[n]
        row['round_one_records'] = r1recs
        # verdict
        v = []
        if certs.get('wempty_c%03d.json' % k, {}).get('ok'):
            v.append('W empty (exact): no perfect game for any state')
        elif s.get('W_cut', {}).get('W') == 'empty':
            v.append('W empty (numerical only)')
        if certs.get('dead_c%03d.json' % k, {}).get('ok'):
            v.append('dead at I (exact)')
        if certs.get('pairsI_%s.json' % tag, {}).get('ok'):
            v.append('at I: ' + certs['pairsI_%s.json' % tag]['statement'] + ' (exact)')
        for nm_, cv in sorted(certs.items()):
            if nm_.startswith('pointsG_') and cv.get('ok'):
                v.append('%s: ' % nm_[:-5] + cv['statement'] + ' (exact at those points)')
        if certs.get('pairsW_%s.json' % tag, {}).get('ok'):
            v.append('any state: ' + certs['pairsW_%s.json' % tag]['statement'] + ' (exact)')
        row['verdict'] = v
        rows.append(row)
    extra = {}
    for f in glob.glob(os.path.join(HERE, 'data', 'extra_*.json')):
        extra[os.path.basename(f)] = json.load(open(f))
    out = {'track': 'Z (Z6c phase-copy family)', 'n_configs': sum(r['n_members'] for r in rows), 'n_classes': len(rows),
           'n_new_classes': sum(r['new'] for r in rows), 'certificate_verification': ver, 'classes': rows, 'extra': extra}
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    print('classes', len(rows), 'certs verified', sum(v['ok'] for v in ver.values()), 'of', len(ver))


if __name__ == '__main__':
    main()
