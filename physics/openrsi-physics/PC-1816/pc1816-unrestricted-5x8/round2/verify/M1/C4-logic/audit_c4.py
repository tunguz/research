#!/usr/bin/env python3
"""Adversarial audit of claim M1/C4 (standard library only; independent of the track's helpers).

Checks
  A. provenance: M1 certificate i <-> MP certificate k <-> provisional k (final state) <-> state cores[i]
     <-> prov_cores[k]; M1 and MP certificates identical apart from 'source'; no relabeling field.
  B. per-certificate facts: settings used, method, distinct-ray flag, any distinct-ray rule, phase_fix,
     mode, stated degree, actual total degree of the Positivstellensatz identity (recomputed here).
  C. attempt log certify_prov.jsonl: 82 attempts, per-settings counts, consistency with the state.
  D. the 579 lazy images: each re-derived here from its core by its relabelling; injectivity of the setting
     map, outcome maps are permutations, image edges cross-setting, identity image present per lazy core.
  E. the 3-setting core: full orbit under injective setting maps into range(5) and outcome permutations,
     computed here; compared with the 'full' section count of the exact formula.
Writes audit_c4.json next to this script.
"""
import gzip
import itertools
import json
import os
import sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
EX = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'steered', 'exact5x8'))


def canon_edge(u, v):
    u, v = (int(u[0]), int(u[1])), (int(v[0]), int(v[1]))
    return (u, v) if u < v else (v, u)


def eset(lst):
    return frozenset(canon_edge(u, v) for u, v in lst)


def parts(es):
    return sorted({w[0] for e in es for w in e})


def total_degree_terms(cert):
    """Max total degree over the terms (products of atoms) and over multiplier*residual products."""
    adeg = {'d0': 1, 'd1': 1, 'd2': 1, 'm01': 2, 'm02': 2, 'm12': 2, 'det': 3, 'q0': 2, 'q1': 2, 'q2': 2,
            'n01': 4, 'n02': 4, 'n12': 4, 'p0': 4, 'p1': 4, 'p2': 4}
    ps = cert['positivstellensatz']
    tdeg = 0
    for t in ps['terms']:
        d = 0
        for nm in t['atoms']:
            d += 2 if nm.startswith('sq') else adeg[nm]
        tdeg = max(tdeg, d)
    rdeg = []
    for r in cert['residuals']:
        rdeg.append(max((sum(m) for m, *_ in r['poly']), default=-1))
    mdeg = 0
    for mlt in ps['multipliers']:
        md = max((sum(mu) for mu, c in mlt['poly']), default=-1)
        mdeg = max(mdeg, md + rdeg[mlt['residual']])
    return tdeg, mdeg, rdeg


def main():
    st = json.load(open(os.path.join(EX, 'state_5x8_final.json')))
    pc = json.load(open(os.path.join(EX, 'prov_cores.json')))['cores']
    log = [json.loads(l) for l in open(os.path.join(EX, 'certify_prov.jsonl'))]
    out = {'problems': []}
    prob = out['problems']

    # ---------------- A. provenance
    cores = st['cores']
    prov = st['provisional']
    assert len(pc) == len(prov)
    out['prov_cores_equal_final_provisional'] = all(eset(pc[k]) == eset(prov[k]['blocked']) for k in range(len(prov)))
    m1 = {}
    for i in range(len(cores)):
        fn = os.path.join(EX, 'certificates', f'M1_core{i:04d}.json')
        m1[i] = json.load(open(fn))
    mp_files = sorted(f for f in os.listdir(os.path.join(EX, 'certificates', 'prov_certs')) if f.endswith('.json'))
    mp = {int(f[7:11]): json.load(open(os.path.join(EX, 'certificates', 'prov_certs', f))) for f in mp_files}
    mapping = {}
    per = []
    for i, c in m1.items():
        src = c['source']
        if src.get('tag') != 'M1' or src.get('core_index') != i:
            prob.append(f'M1 cert {i}: source {src}')
        how = src.get('how', '')
        k = int(how.split()[1]) if how.startswith('provisional ') else None
        info = st['core_info'][i]
        if info['how'] != how:
            prob.append(f'core_info {i} how mismatch')
        mapping[i] = k
        if k not in mp:
            prob.append(f'M1 cert {i}: MP cert for provisional {k} missing')
            continue
        a = {kk: vv for kk, vv in c.items() if kk != 'source'}
        b = {kk: vv for kk, vv in mp[k].items() if kk != 'source'}
        same = json.dumps(a, sort_keys=True) == json.dumps(b, sort_keys=True)
        if not same:
            prob.append(f'M1 cert {i} differs from MP cert {k} beyond source')
        if mp[k]['source'] != {'tag': 'MP', 'core_index': k}:
            prob.append(f'MP cert {k}: source {mp[k]["source"]}')
        if 'relabeling' in c or 'relabeling' in mp[k]:
            prob.append(f'cert {i}/{k} carries a relabeling')
        ce = eset(c['edges'])
        if not (ce == eset(cores[i]) == eset(prov[k]['blocked']) == eset(pc[k])):
            prob.append(f'edge sets differ for M1 {i} / prov {k}')
        if prov[k].get('superseded_by_exact') != i:
            prob.append(f'provisional {k} superseded_by_exact = {prov[k].get("superseded_by_exact")} != {i}')
        if prov[k].get('reason') != 'no exact certificate':
            prob.append(f'provisional {k} reason {prov[k].get("reason")}')
        # ---------------- B. per-certificate facts
        rules = Counter(f['rule'] for f in c['facts'])
        indep = Counter(f['indep']['kind'] for f in c['facts'] if f.get('rule') == 'perp')
        tdeg, mdeg, rdeg = total_degree_terms(c)
        ps = c['positivstellensatz']
        per.append({'M1': i, 'prov': k, 'P': c['P'], 'settings_used': len(parts(ce)), 'edges': len(ce),
                    'method': c['method'], 'distinct_rays_flag': bool(c['assumptions'].get('distinct_rays')),
                    'assumptions': c['assumptions'], 'phase_fix': bool(c.get('phase_fix', False)),
                    'mode': c.get('mode'), 'reference': c.get('reference'), 'degree_field': ps.get('degree'),
                    'max_term_degree': tdeg, 'max_multiplier_x_residual_degree': mdeg,
                    'residual_degrees': rdeg, 'n_facts': len(c['facts']), 'rules': dict(rules),
                    'perp_independence_kinds': dict(indep), 'n_multipliers': len(ps['multipliers']),
                    'n_terms': len(ps['terms']), 'power_limit': c.get('power_limit')})
    out['per_certificate'] = per
    out['mp_files'] = len(mp_files)
    out['mp_indices'] = sorted(mp)
    out['m1_to_prov'] = mapping
    out['mp_unused'] = sorted(set(mp) - set(mapping.values()))
    out['summary'] = {
        'n_certs': len(per),
        'methods': dict(Counter(p['method'] for p in per)),
        'settings_used': dict(Counter(p['settings_used'] for p in per)),
        'distinct_flag_true': sum(p['distinct_rays_flag'] for p in per),
        'distinct_rays_independence_used': sum(p['perp_independence_kinds'].get('distinct_rays', 0) for p in per),
        'phase_fix': sum(p['phase_fix'] for p in per),
        'phase_fix_cores': [p['M1'] for p in per if p['phase_fix']],
        'degree_field_range': [min(p['degree_field'] for p in per), max(p['degree_field'] for p in per)],
        'degree_field_hist': dict(sorted(Counter(p['degree_field'] for p in per).items())),
        'max_term_degree_range': [min(p['max_term_degree'] for p in per), max(p['max_term_degree'] for p in per)],
        'max_identity_degree_range': [min(max(p['max_term_degree'], p['max_multiplier_x_residual_degree']) for p in per),
                                      max(max(p['max_term_degree'], p['max_multiplier_x_residual_degree']) for p in per)],
        'modes': dict(Counter(p['mode'] for p in per)),
        'schmidt_rank_assumption': dict(Counter(str(p['assumptions'].get('schmidt_rank')) for p in per)),
    }

    # ---------------- C. attempt log
    att = {}
    for r in log:
        if r['prov'] in att:
            prob.append(f'attempt log: provisional {r["prov"]} attempted twice')
        att[r['prov']] = r
        k = r['prov']
        es = eset(prov[k]['blocked'])
        if r['edges'] != len(es) or r['settings'] != len(parts(es)):
            prob.append(f'attempt log: provisional {k} size mismatch')
        if prov[k].get('reason') != 'no exact certificate':
            prob.append(f'attempt log: provisional {k} reason {prov[k].get("reason")}')
        if r['certified'] != (k in mp):
            prob.append(f'attempt log: provisional {k} certified={r["certified"]} but MP file present={k in mp}')
    cnt = Counter((r['settings'], r['certified']) for r in log)
    out['attempts'] = {'n': len(log), 'by_settings_certified': {f'{s}:{c}': n for (s, c), n in sorted(cnt.items())}}
    allprov_settings = Counter(len(parts(eset(p['blocked']))) for p in prov)
    out['provisional_all'] = {'n': len(prov), 'by_settings': dict(allprov_settings),
                              'reasons': dict(Counter(p.get('reason') for p in prov)),
                              'not_attempted_by_settings': dict(Counter(len(parts(eset(p['blocked'])))
                                                                        for k, p in enumerate(prov) if k not in att))}

    # ---------------- D. lazy images
    lz = st['lazy_images']
    bad = []
    per_core = Counter()
    seen = set()
    dup = 0
    ident_present = set()
    for n, li in enumerate(lz):
        ci = li['core']
        core = eset(cores[ci])
        ps_ = parts(core)
        sig = {int(a): int(b) for a, b in li['relabel']['settings'].items()}
        pis = {int(a): list(map(int, b)) for a, b in li['relabel']['outcomes'].items()}
        if sorted(sig) != ps_ or sorted(pis) != ps_:
            bad.append((n, 'relabel domain != settings of core'))
            continue
        if len(set(sig.values())) != len(sig) or not all(0 <= v < st['P'] for v in sig.values()):
            bad.append((n, 'setting map not injective / out of range'))
            continue
        if not all(sorted(p) == [0, 1, 2] for p in pis.values()):
            bad.append((n, 'outcome map not a permutation'))
            continue
        img = frozenset(canon_edge((sig[u[0]], pis[u[0]][u[1]]), (sig[v[0]], pis[v[0]][v[1]])) for u, v in core)
        if img != eset(li['edges']):
            bad.append((n, 'image != recorded edges'))
            continue
        if any(u[0] == v[0] for u, v in img):
            bad.append((n, 'edge inside a setting'))
        if (ci, img) in seen:
            dup += 1
        seen.add((ci, img))
        per_core[ci] += 1
        if img == core:
            ident_present.add(ci)
    lazy_cores = [i for i in range(len(cores)) if len(parts(eset(cores[i]))) > st['full_max']]
    full_cores = [i for i in range(len(cores)) if len(parts(eset(cores[i]))) <= st['full_max']]
    out['lazy'] = {'n_images': len(lz), 'bad': bad, 'duplicates': dup, 'per_core': dict(sorted(per_core.items())),
                   'lazy_cores': lazy_cores, 'lazy_cores_without_identity_image': sorted(set(lazy_cores) - ident_present),
                   'full_cores': full_cores, 'full_cores_with_lazy_images': sorted(set(full_cores) & set(per_core))}
    if bad:
        prob.append(f'{len(bad)} bad lazy images')

    # ---------------- E. full orbit of the <= full_max-setting cores
    orb = {}
    for ci in full_cores:
        core = eset(cores[ci])
        ps_ = parts(core)
        images = set()
        nmaps = 0
        for f in itertools.permutations(range(st['P']), len(ps_)):
            sig = dict(zip(ps_, f))
            for perms in itertools.product(itertools.permutations(range(3)), repeat=len(ps_)):
                pis = dict(zip(ps_, perms))
                nmaps += 1
                images.add(frozenset(canon_edge((sig[u[0]], pis[u[0]][u[1]]), (sig[v[0]], pis[v[0]][v[1]]))
                                     for u, v in core))
        orb[ci] = {'settings': ps_, 'maps': nmaps, 'distinct_images': len(images)}
    out['full_orbits'] = orb
    fj = os.path.join(EX, 'proof', 'P5B8_M1.json')
    if os.path.exists(fj):
        sec = dict(json.load(open(fj))['sections'])
        out['exact_formula_sections'] = {'full': sec.get('full'), 'lazy': sec.get('lazy')}
        if sec.get('full') != sum(o['distinct_images'] for o in orb.values()):
            prob.append('full section count != orbit size computed here')
        if sec.get('lazy') != len(lz):
            prob.append('lazy section count != number of lazy images')
    json.dump(out, open(os.path.join(HERE, 'audit_c4.json'), 'w'), indent=1, default=str)
    print(json.dumps(out['summary'], indent=1))
    print(json.dumps(out['attempts']), json.dumps(out['provisional_all']))
    print(json.dumps({k: v for k, v in out['lazy'].items() if k != 'per_core'}))
    print(json.dumps(out['full_orbits']), json.dumps(out.get('exact_formula_sections')))
    print('mp_unused', out['mp_unused'], 'prov_cores_equal_final_provisional', out['prov_cores_equal_final_provisional'])
    print('PROBLEMS', len(prob))
    for p in prob:
        print('  ', p)


if __name__ == '__main__':
    main()
