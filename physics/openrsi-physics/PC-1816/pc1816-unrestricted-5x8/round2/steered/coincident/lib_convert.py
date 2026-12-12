#!/usr/bin/env python3
"""Re-certify archived G-adjacency cores in the coincident-ray model (track M2).

For every archived core (edge list), run the extended closure (cclosure.certify_comb) with
premises E = the core's edges, C = {}, N = every cross pair of the P settings (this is the old
distinct-ray assumption, now as explicit literals), then a deletion filter that drops
non-coincidence premises first.  The result is a partial assignment (E', {}, N') with an exact
certificate, re-checked by check_coinc.py: its blocking clause  OR not e(E')  OR c(N')  is valid
in the coincident-ray model.  N' = {} means the core is unrealizable for EVERY configuration,
coincident rays included; otherwise exactly the listed pairs must be non-coincident.
usage: lib_convert.py --P 5 --out lib/P5.json --certs lib/P5_certs TAG=STATE.json ...
"""
import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import cmodel as M          # noqa: E402
import cclosure as CC       # noqa: E402
import check_coinc as CK    # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--P', type=int, default=5)
    ap.add_argument('--out', required=True)
    ap.add_argument('--certs', required=True)
    ap.add_argument('--power-limit', type=int, default=4)
    ap.add_argument('--time-limit', type=float, default=1e9)
    ap.add_argument('sources', nargs='+')
    a = ap.parse_args()
    t0 = time.time()
    os.makedirs(a.certs, exist_ok=True)
    P = a.P
    cross = [(u, v) for u in M.verts(P) for v in M.verts(P) if u < v and u[0] != v[0]]
    lib = {'P': P, 'entries': [], 'sources': a.sources}
    seen = set()
    for src in a.sources:
        tag, path = src.split('=', 1)
        st = json.load(open(path))
        for k, C in enumerate(st['cores']):
            if time.time() - t0 > a.time_limit:
                break
            E = sorted({M.vk(tuple(p[0]), tuple(p[1])) for p in C})
            if max(w[0] for p in E for w in p) >= P:
                continue
            key = tuple(E)
            if key in seen:
                continue
            seen.add(key)
            ent = {'tag': tag, 'index': k, 'edges': len(E)}
            cert, used = CC.core_filter_full(P, E, [], cross, a.power_limit)
            if cert is None:
                ent['certified'] = False
            else:
                cj = {kk: [[list(p[0]), list(p[1])] for p in used[kk]] for kk in ('E', 'C', 'N')}
                fn = f'{tag}_{k:04d}.json'
                cert = json.loads(json.dumps(cert))
                cert['source'] = {'archive': tag, 'archive_index': k, 'core_index': len(lib['entries'])}
                CK.check(cert, cj)
                json.dump(cert, open(os.path.join(a.certs, fn), 'w'))
                ent.update({'certified': True, 'core': cj, 'N': len(used['N']), 'E_used': len(used['E']),
                            'cert_file': fn, 'settings': len({w[0] for p in used['E'] + used['N'] for w in p}),
                            'contradiction': cert['contradiction']['rule']})
            lib['entries'].append(ent)
        print(f'[{time.time()-t0:6.0f}s] {tag}: done', flush=True)
    ok = [e for e in lib['entries'] if e['certified']]
    lib['summary'] = {'cores': len(lib['entries']), 'certified': len(ok),
                      'certified_no_N': sum(1 for e in ok if e['N'] == 0),
                      'N_hist': {str(n): sum(1 for e in ok if e['N'] == n) for n in sorted({e['N'] for e in ok})},
                      'seconds': round(time.time() - t0, 1)}
    for tag in sorted({e['tag'] for e in lib['entries']}):
        es = [e for e in lib['entries'] if e['tag'] == tag]
        lib['summary'][tag] = {'cores': len(es), 'certified': sum(e['certified'] for e in es),
                               'certified_no_N': sum(1 for e in es if e['certified'] and e['N'] == 0)}
    json.dump(lib, open(a.out, 'w'))
    print(json.dumps(lib['summary']), flush=True)


if __name__ == '__main__':
    main()
