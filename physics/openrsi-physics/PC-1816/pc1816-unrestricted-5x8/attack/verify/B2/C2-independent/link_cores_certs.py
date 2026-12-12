#!/usr/bin/env python3
"""C2 link check: the 25 cores whose orbits make up the CNF tail (state_fresh.json) are exactly the edge sets
recorded in the 25 certificate files (as edge sets), and core_info.images_blocked equals the independently
computed orbit sizes (logs/regen_compare.json).  Certificates themselves are NOT re-verified here."""
import json, os
T = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/cegar4x11'
HERE = os.path.dirname(os.path.abspath(__file__))
st = json.load(open(f'{T}/state_fresh.json'))
orb = json.load(open(f'{HERE}/logs/regen_compare.json'))['per_core_orbit_sizes']
canon = lambda E: frozenset(frozenset(map(tuple, e)) for e in E)
rows = []
for k, (C, info) in enumerate(zip(st['cores'], st['core_info'])):
    cert = json.load(open(f'{T}/certificates/{info["cert_file"]}'))
    rows.append({'k': k, 'edges_match': canon(cert['edges']) == canon(C), 'cert_core_index': cert['source']['core_index'],
                 'method': cert['method'], 'distinct_rays': cert['assumptions'].get('distinct_rays'),
                 'images_blocked': info['images_blocked'], 'orbit_indep': orb[k]})
res = {'n': len(rows), 'all_edges_match': all(r['edges_match'] for r in rows),
       'all_index_match': all(r['cert_core_index'] == r['k'] for r in rows),
       'all_images_match': all(r['images_blocked'] == r['orbit_indep'] for r in rows),
       'methods': sorted({r['method'] for r in rows}), 'any_distinct_rays': any(r['distinct_rays'] for r in rows)}
print(json.dumps(res))
json.dump({'summary': res, 'rows': rows}, open(f'{HERE}/logs/link_cores_certs.json', 'w'), indent=1)
