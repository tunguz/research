#!/usr/bin/env python3
"""C5-logic r2: blocking every relabelled image of a core is sound only if the image is unrealizable too.
Check it directly: relabel each stored replicate (and main-run) certificate by random relabellings
(settings permutation + outcome permutation per setting, applied to edges and to every vertex in the
facts) and check the relabelled certificate against the relabelled core with B2's independent checker
and B1's checker (without core matching).  Writes r2_relabel_certs.json.
"""
import itertools
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
B2 = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'exact', 'cegar4x11'))
sys.path.insert(0, B2)
import b2util as U  # noqa: E402,F401
import check_comb_independent as CI  # noqa: E402
import check_certificates as CK  # noqa: E402


def relabel_cert(cert, sig, pis):
    def m(w):
        return [sig[w[0]], pis[w[0]][w[1]]]
    c = json.loads(json.dumps(cert))
    c.pop('source', None)
    c['edges'] = [[m(u), m(v)] for u, v in c['edges']]
    for f in c['facts']:
        f['a'], f['b'] = m(f['a']), m(f['b'])
        if 'pair' in f:
            f['pair'] = [m(f['pair'][0]), m(f['pair'][1])]
    return c


def main():
    rng = random.Random(20261207)
    perms3 = list(itertools.permutations(range(3)))
    runs = [('main', os.path.join(B2, 'state_fresh.json'), os.path.join(B2, 'certificates'))]
    for nm in ('rep_glucose4_snone', 'rep_cadical195_s1', 'rep_maplechrono_s2', 'rep_minisat22_s3'):
        d = os.path.join(B2, 'runs', nm)
        runs.append((nm, os.path.join(d, 'state.json'), os.path.join(d, 'certificates')))
    total = ok = 0
    fails = []
    for nm, sp, cd in runs:
        st = json.load(open(sp))
        P = st['P']
        for k, info in enumerate(st['core_info']):
            cert = json.load(open(os.path.join(cd, info['cert_file'])))
            for r in range(4):
                sig = list(range(P))
                rng.shuffle(sig)
                pis = [list(rng.choice(perms3)) for _ in range(P)]
                c2 = relabel_cert(cert, sig, pis)
                core2 = {frozenset((tuple(u), tuple(v))) for u, v in c2['edges']}
                total += 1
                try:
                    CI.check(c2, core2, P)
                    CK.check_certificate(c2, None)
                    ok += 1
                except Exception as ex:   # noqa: BLE001
                    fails.append(f'{nm} core {k} relabel {r}: {ex}')
    res = {'relabelled_certificates_checked': total, 'ok': ok, 'failures': fails[:20]}
    print(json.dumps(res))
    with open(os.path.join(HERE, 'r2_relabel_certs.json'), 'w') as f:
        json.dump(res, f, indent=1)


if __name__ == '__main__':
    main()
