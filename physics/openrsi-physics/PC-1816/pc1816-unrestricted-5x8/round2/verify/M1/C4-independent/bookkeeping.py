#!/usr/bin/env python3
"""Independent bookkeeping checks for claim C4 (track M1): counts in the attempt log, M1/MP
certificate identity, core <-> provisional mapping, lazy images as genuine relabelled images, and
the orbit of the 3-setting core.  Own code; reads the track's JSON files only."""
import itertools
import json
import os
from collections import Counter

E = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/exact5x8'
OUT = os.path.dirname(os.path.abspath(__file__))


def es(lst):
    return frozenset(frozenset((tuple(u), tuple(v))) for u, v in lst)


def nset(lst):
    return len({w[0] for e in lst for w in e})


def relabel(edges, sig, pis):
    return frozenset(frozenset(((sig[u[0]], pis[u[0]][u[1]]), (sig[v[0]], pis[v[0]][v[1]]))) for u, v in edges)


def orbit(edges, P):
    edges = [tuple(map(tuple, e)) for e in edges]
    parts = sorted({w[0] for e in edges for w in e})
    imgs = set()
    for f in itertools.permutations(range(P), len(parts)):
        sig = dict(zip(parts, f))
        for perms in itertools.product(itertools.permutations(range(3)), repeat=len(parts)):
            imgs.add(relabel(edges, sig, dict(zip(parts, perms))))
    return imgs


def main():
    rep = {}
    st = json.load(open(os.path.join(E, 'state_5x8_final.json')))
    prov = json.load(open(os.path.join(E, 'prov_cores.json')))['cores']
    P = st['P']
    # ---------------------------------------------------------------- attempt log
    att = [json.loads(l) for l in open(os.path.join(E, 'certify_prov.jsonl')) if l.strip()]
    rep['attempt_lines'] = len(att)
    idx = [a['prov'] for a in att]
    rep['attempt_distinct_prov'] = len(set(idx))
    rep['attempt_duplicates'] = [k for k, c in Counter(idx).items() if c > 1]
    by_set = Counter()
    cert_by_set = Counter()
    mism = []
    for a in att:
        C = prov[a['prov']]
        ns = nset(C)
        if ns != a['settings'] or len(es(C)) != a['edges']:
            mism.append(a['prov'])
        by_set[ns] += 1
        if a.get('certified'):
            cert_by_set[ns] += 1
    rep['attempted_by_settings_recomputed'] = dict(sorted(by_set.items()))
    rep['certified_by_settings_recomputed'] = dict(sorted(cert_by_set.items()))
    rep['attempt_log_setting_or_edge_count_mismatch'] = mism
    certified = sorted(a['prov'] for a in att if a.get('certified'))
    rep['certified_prov_indices'] = certified
    mp_files = sorted(int(f[7:11]) for f in os.listdir(os.path.join(E, 'certificates', 'prov_certs'))
                      if f.startswith('MP_core') and f.endswith('.json'))
    rep['mp_files_equal_certified_set'] = mp_files == certified
    rep['attempt_log_methods'] = dict(Counter(a.get('method') for a in att if a.get('certified')))
    rep['attempt_log_distinct_rays_true'] = [a['prov'] for a in att if a.get('certified') and a.get('distinct_rays')]
    rep['attempt_log_degrees'] = dict(sorted(Counter(a.get('degree') for a in att if a.get('certified')).items()))
    # not attempted provisional cores
    rep['n_provisional'] = len(prov)
    rep['n_not_attempted'] = len(set(range(len(prov))) - set(idx))
    # ---------------------------------------------------------------- M1 <-> MP
    pairs = []
    ok_same = True
    for k, ci in enumerate(st['core_info']):
        how = ci['how']
        j = int(how.split()[1])
        m1 = json.load(open(os.path.join(E, 'certificates', ci['cert_file'])))
        mp = json.load(open(os.path.join(E, 'certificates', 'prov_certs', f'MP_core{j:04d}.json')))
        a = {x: y for x, y in m1.items() if x != 'source'}
        b = {x: y for x, y in mp.items() if x != 'source'}
        same = a == b
        core_eq = es(st['cores'][k]) == es(prov[j])
        blocked_eq = es(st['provisional'][j]['blocked']) == es(prov[j])
        sup = st['provisional'][j].get('superseded_by_exact')
        pairs.append({'M1': k, 'prov': j, 'cert_identical_except_source': same, 'core_equals_prov': core_eq,
                      'state_provisional_blocked_equals_prov_cores': blocked_eq, 'superseded_by_exact': sup,
                      'settings': nset(st['cores'][k]), 'phase_fix': bool(m1.get('phase_fix')),
                      'degree': m1['positivstellensatz']['degree'], 'method': m1['method'],
                      'distinct_rays': bool(m1['assumptions'].get('distinct_rays')),
                      'm1_source': m1.get('source'), 'mp_source': mp.get('source')})
        ok_same &= same and core_eq and blocked_eq and sup == k
    rep['m1_mp_pairs'] = pairs
    rep['m1_mp_all_consistent'] = ok_same
    rep['m1_prov_set_equals_certified_set'] = sorted(p['prov'] for p in pairs) == certified
    rep['counts'] = {'n_certs': len(pairs),
                     'by_settings': dict(sorted(Counter(p['settings'] for p in pairs).items())),
                     'phase_fix': sum(p['phase_fix'] for p in pairs),
                     'degree_min': min(p['degree'] for p in pairs), 'degree_max': max(p['degree'] for p in pairs),
                     'methods': dict(Counter(p['method'] for p in pairs)),
                     'distinct_rays': sum(p['distinct_rays'] for p in pairs)}
    # distinctness of the 29 cores up to relabelling (orbit comparison)
    # ---------------------------------------------------------------- lazy images
    li = st['lazy_images']
    rep['lazy_images_total'] = len(li)
    bad = []
    conv_used = Counter()
    per_core = Counter()
    distinct = set()
    for n, x in enumerate(li):
        k = x['core']
        C = st['cores'][k]
        img = es(x['edges'])
        distinct.add(img)
        per_core[k] += 1
        sig = {int(a): b for a, b in x['relabel']['settings'].items()}
        pis = {int(a): b for a, b in x['relabel']['outcomes'].items()}
        okk = False
        # convention 1: new outcome = pis[x][old]
        try:
            if relabel([tuple(map(tuple, e)) for e in C], sig, pis) == img:
                okk = True
                conv_used['forward'] += 1
        except (KeyError, IndexError):
            pass
        valid_map = (len(set(sig.values())) == len(sig) and all(0 <= v < P for v in sig.values())
                     and all(sorted(p) == [0, 1, 2] for p in pis.values()))
        if not (okk and valid_map):
            bad.append(n)
    rep['lazy_images_bad'] = bad
    rep['lazy_images_distinct'] = len(distinct)
    rep['lazy_images_per_core'] = dict(sorted(per_core.items()))
    lazy_cores = sorted(k for k, ci in enumerate(st['core_info']) if ci['blocking'] == 'lazy')
    full_cores = sorted(k for k, ci in enumerate(st['core_info']) if ci['blocking'] == 'full')
    rep['lazy_cores'] = lazy_cores
    rep['full_cores'] = full_cores
    rep['lazy_images_reference_only_lazy_cores'] = set(per_core) <= set(lazy_cores)
    rep['every_lazy_core_has_identity_image'] = all(
        any(x['core'] == k and es(x['edges']) == es(st['cores'][k]) for x in li) for k in lazy_cores)
    rep['lazy_cores_without_images'] = [k for k in lazy_cores if per_core[k] == 0]
    # ---------------------------------------------------------------- full orbit of 3-setting cores
    rep['full_core_settings'] = {k: nset(st['cores'][k]) for k in full_cores}
    rep['full_core_orbit_size_P5'] = {k: len(orbit(st['cores'][k], P)) for k in full_cores}
    rep['full_core_images_in_lazy_list'] = sum(1 for x in li if x['core'] in full_cores)
    # orbit sizes of lazy cores (how much of each orbit the 579 images cover)
    cover = {}
    for k in lazy_cores:
        if nset(st['cores'][k]) <= 4:
            orb = orbit(st['cores'][k], P)
            imgs = {es(x['edges']) for x in li if x['core'] == k}
            cover[k] = {'orbit': len(orb), 'recorded_images': len(imgs), 'images_in_orbit': len(imgs & orb)}
    rep['lazy_core_orbit_coverage_4set'] = cover
    print(json.dumps({k: v for k, v in rep.items() if k not in ('m1_mp_pairs',)}, indent=1, default=str))
    json.dump(rep, open(os.path.join(OUT, 'bookkeeping.json'), 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
