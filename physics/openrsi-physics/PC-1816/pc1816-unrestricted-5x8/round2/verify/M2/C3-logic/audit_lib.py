#!/usr/bin/env python3
"""Verifier C3-logic: audit lib/P5.json and lib/P5_certs_v2 against the four source archives.
Checks: (1) the distinct-core list (dedupe order, P < 5 filter) is reproduced; (2) every certificate
file corresponds to one certified entry, its edges are a SUBSET of the archived core's edges, it has
no coincidence premises and only cross-setting non-coincidences; (3) all counts in the claim are
recomputed from the certificate files themselves (not from P5.json); (4) A3 exact/numerical labels.
"""
import collections
import json
import os
import sys

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
LIB = os.path.join(ROOT, 'round2/steered/coincident/lib')
SRC = os.path.join(ROOT, 'round2/steered/coincident')


def vk(p):
    a, b = tuple(p[0]), tuple(p[1])
    return (a, b) if a < b else (b, a)


def main():
    lib = json.load(open(os.path.join(LIB, 'P5.json')))
    out = {}
    # (1) reproduce the distinct list
    seen = set()
    expected = []
    archives = {}
    for src in lib['sources']:
        tag, path = src.split('=', 1)
        st = json.load(open(os.path.join(SRC, path)))
        archives[tag] = st
        skipped_P = 0
        dups = 0
        for k, C in enumerate(st['cores']):
            E = sorted({vk(p) for p in C})
            if max(w[0] for p in E for w in p) >= 5:
                skipped_P += 1
                continue
            if tuple(E) in seen:
                dups += 1
                continue
            seen.add(tuple(E))
            expected.append((tag, k))
        out[f'{tag}_archive'] = {'archived': len(st['cores']), 'skipped_P>=5': skipped_P, 'duplicates': dups}
    got = [(e['tag'], e['index']) for e in lib['entries']]
    out['distinct_list_reproduced'] = (got == expected)
    out['distinct_cores'] = len(expected)
    # (2)+(3) from the certificate files
    cdir = os.path.join(LIB, 'P5_certs_v2')
    per = collections.defaultdict(lambda: {'certified': 0, 'no_N': 0, 'N_hist': collections.Counter()})
    hist = collections.Counter()
    problems = []
    cert_keys = set()
    for fn in sorted(os.listdir(cdir)):
        c = json.load(open(os.path.join(cdir, fn)))
        s = c['source']
        tag, k, ci = s['archive'], s['archive_index'], s['core_index']
        ent = lib['entries'][ci]
        if (ent['tag'], ent['index']) != (tag, k) or ent.get('cert_file') != fn:
            problems.append([fn, 'source/core_index mismatch'])
        cert_keys.add((tag, k))
        core = {vk(p) for p in archives[tag]['cores'][k]}
        E = {vk(p) for p in c['edges']}
        if not E <= core:
            problems.append([fn, 'edges not a subset of the archived core', sorted(E - core)])
        if c.get('coincidences'):
            problems.append([fn, 'has coincidence premises'])
        N = [vk(p) for p in c.get('noncoincidences', [])]
        if any(a[0] == b[0] for a, b in N):
            problems.append([fn, 'same-setting N'])
        if any(vk(p) in core for p in c.get('noncoincidences', [])):
            problems.append([fn, 'N pair is also an edge of the core (harmless but odd)'])
        # P5.json entry agreement
        if ent.get('N') != len(N) or sorted(map(list, map(lambda t: [list(t[0]), list(t[1])], N))) != sorted(ent['core']['N']):
            problems.append([fn, 'N differs from P5.json entry'])
        per[tag]['certified'] += 1
        per[tag]['N_hist'][len(N)] += 1
        hist[len(N)] += 1
        if not N:
            per[tag]['no_N'] += 1
    lib_cert = {(e['tag'], e['index']) for e in lib['entries'] if e['certified']}
    out['cert_files_match_certified_entries'] = (cert_keys == lib_cert)
    out['certified_total'] = sum(v['certified'] for v in per.values())
    out['no_N_total'] = hist[0]
    out['N_hist'] = {str(k): v for k, v in sorted(hist.items())}
    out['per_source'] = {t: {'certified': v['certified'], 'no_N': v['no_N'],
                             'N_hist': {str(a): b for a, b in sorted(v['N_hist'].items())}}
                         for t, v in sorted(per.items())}
    out['per_source_cores'] = dict(collections.Counter(e['tag'] for e in lib['entries']))
    out['problems'] = problems
    # (4) A3 labels
    a3 = archives['A3main']
    exact_idx = {i for i, ci in enumerate(a3['core_info']) if ci.get('exact')}
    exco_idx = {i for i, ci in enumerate(a3['core_info']) if ci.get('exact_coincident')}
    certA3 = {k for (t, k) in cert_keys if t == 'A3main'}
    noN_A3 = set()
    for fn in os.listdir(cdir):
        c = json.load(open(os.path.join(cdir, fn)))
        if c['source']['archive'] == 'A3main' and not c.get('noncoincidences'):
            noN_A3.add(c['source']['archive_index'])
    out['A3main_labels'] = {'exact': len(exact_idx), 'exact_coincident_in_round1': len(exco_idx),
                            'certified_equals_exact': certA3 == exact_idx,
                            'noN_certified': len(noN_A3),
                            'round1_exact_coincident_but_needs_N_now': sorted(exco_idx - noN_A3),
                            'noN_now_but_not_round1_exact_coincident': sorted(noN_A3 - exco_idx)}
    a3c = archives['A3coinc']
    entsC = [e for e in lib['entries'] if e['tag'] == 'A3coinc']
    lab = collections.Counter()
    for e in entsC:
        ci = a3c['core_info'][e['index']]
        lab[(ci.get('kind'), bool(e['certified']), e.get('N'))] += 1
    out['A3coinc_labels_vs_cert'] = {repr(k): v for k, v in lab.items()}
    out['A3coinc_needsN'] = [[e['index'], e['cert_file'], e['core']] for e in entsC if e['certified'] and e['N']]
    json.dump(out, open(sys.argv[1], 'w'), indent=1)
    print(json.dumps(out, indent=1)[:6000])


if __name__ == '__main__':
    main()
