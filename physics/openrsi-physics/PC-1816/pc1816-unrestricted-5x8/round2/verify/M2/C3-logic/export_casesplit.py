#!/usr/bin/env python3
"""Verifier C3-logic: export exact case-split certificates for the library cores whose every
coincidence case closes (closure_probe.jsonl, T3_all_cases_close).  For such a core with library
certificate (E', N') the cases are indexed by S = {n in N' : n coincident}:
   S = {}   : the library certificate itself (all of N' non-coincident),
   S != {}  : a new certificate with coincidences C = S and non-coincidences N' \\ S.
Every configuration falls in exactly one case, so the core is unrealizable for EVERY configuration.
The new certificates are written to casesplit_certs/ and must pass check_coinc.py and indep_check.py.
"""
import itertools
import json
import os
import sys

sys.dont_write_bytecode = True
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
TRACK = os.path.join(ROOT, 'round2/steered/coincident')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, TRACK)
import cclosure as CC  # noqa: E402


def vk(p):
    a, b = tuple(p[0]), tuple(p[1])
    return (a, b) if a < b else (b, a)


def main():
    R = [json.loads(l) for l in open(os.path.join(HERE, 'closure_probe.jsonl'))]
    R = [r for r in R if r['T3_all_cases_close']]
    lib = json.load(open(os.path.join(TRACK, 'lib/P5.json')))
    arch = {}
    for src in lib['sources']:
        tag, path = src.split('=', 1)
        arch[tag] = json.load(open(os.path.join(TRACK, path)))['cores']
    od = os.path.join(HERE, 'casesplit_certs')
    os.makedirs(od, exist_ok=True)
    manifest = []
    for r in sorted(R, key=lambda r: r['file']):
        c0 = json.load(open(os.path.join(TRACK, 'lib/P5_certs_v2', r['file'])))
        s = c0['source']
        E_all = sorted({vk(p) for p in arch[s['archive']][s['archive_index']]})
        N = sorted(vk(p) for p in c0['noncoincidences'])
        cases = [{'S': [], 'cert': 'lib/P5_certs_v2/' + r['file']}]
        for k in range(1, len(N) + 1):
            for S in itertools.combinations(N, k):
                rest = [q for q in N if q not in S]
                cert, used = CC.certify_comb(5, E_all, list(S), rest, 4)
                assert cert is not None, (r['file'], S)
                # premises used must be inside the case hypotheses
                assert set(map(tuple, used['C'])) <= set(S) and set(map(tuple, used['N'])) <= set(rest)
                assert set(used['E']) <= set(E_all)
                cert = json.loads(json.dumps(cert))
                cert['source'] = {'archive': s['archive'], 'archive_index': s['archive_index'],
                                  'case_S': [[list(a), list(b)] for a, b in S], 'library_cert': r['file']}
                fn = f"{r['file'][:-5]}_case{len(cases)}.json"
                json.dump(cert, open(os.path.join(od, fn), 'w'))
                cases.append({'S': [[list(a), list(b)] for a, b in S], 'cert': 'casesplit_certs/' + fn,
                              'used_C': len(used['C']), 'used_N': len(used['N']),
                              'contradiction': cert['contradiction']['rule']})
        manifest.append({'library_cert': r['file'], 'archive': s['archive'], 'archive_index': s['archive_index'],
                         'N_pairs': [[list(a), list(b)] for a, b in N], 'cases': cases,
                         'covers_all_2^k_cases': len(cases) == 2 ** len(N)})
    json.dump(manifest, open(os.path.join(HERE, 'casesplit_manifest.json'), 'w'), indent=1)
    print(json.dumps([[m['library_cert'], len(m['N_pairs']), m['covers_all_2^k_cases'],
                       [c.get('contradiction') for c in m['cases'][1:]]] for m in manifest]))


if __name__ == '__main__':
    main()
