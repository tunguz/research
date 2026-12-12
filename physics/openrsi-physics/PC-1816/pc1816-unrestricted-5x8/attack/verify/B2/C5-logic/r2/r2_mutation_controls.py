#!/usr/bin/env python3
"""C5-logic r2: negative controls -- "passes both checkers" must not be vacuous for the replicate
certificates.  For each of the 126 replicate certificates apply targeted corruptions and require that
BOTH checkers reject:
  drop_edge : delete one edge that an 'edge' fact uses, from the certificate AND from the core;
  exp_shift : add +1 to the exponent (m or k) of the LAST derived fact (the one the contradiction rests on
              or its premise chain), a fact that is certainly used;
  core_swap : check certificate k against core k+1 of the same run (core matching).
Writes r2_mutation_controls.json.
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
B2 = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'exact', 'cegar4x11'))
sys.path.insert(0, B2)
import b2util as U  # noqa: E402,F401
import check_comb_independent as CI  # noqa: E402
import check_certificates as CK  # noqa: E402


def rejects(cert, core, P, tag=None, cores=None):
    r1 = r2 = False
    try:
        CI.check(cert, core, P)
    except Exception:          # noqa: BLE001
        r1 = True
    try:
        CK.check_certificate(cert, cores)
    except Exception:          # noqa: BLE001
        r2 = True
    return r1, r2


def main():
    res = {}
    for nm in ('rep_glucose4_snone', 'rep_cadical195_s1', 'rep_maplechrono_s2', 'rep_minisat22_s3'):
        d = os.path.join(B2, 'runs', nm)
        st = json.load(open(os.path.join(d, 'state.json')))
        P, tag = st['P'], st['tag']
        for k, info in enumerate(st['core_info']):
            cert = json.load(open(os.path.join(d, 'certificates', info['cert_file'])))
            # drop_edge
            c = json.loads(json.dumps(cert))
            used = next(f for f in c['facts'] if f['rule'] == 'edge')
            e = {tuple(used['a']), tuple(used['b'])}
            c['edges'] = [uv for uv in c['edges'] if {tuple(uv[0]), tuple(uv[1])} != e]
            core = {frozenset((tuple(u), tuple(v))) for u, v in c['edges']}
            cores = {tag: [c['edges'] if j == k else st['cores'][j] for j in range(len(st['cores']))]}
            r = rejects(c, core, P, tag, cores)
            res.setdefault('drop_edge', []).append(r)
            # exp_shift on the last derived fact
            c = json.loads(json.dumps(cert))
            f = [g for g in c['facts'] if g['rule'] not in ('setting', 'edge')][-1]
            if f['type'] == 'REL':
                f['m'] = int(f['m']) + 1
            else:
                f['k'] = int(f['k']) + 1
            core = {frozenset((tuple(u), tuple(v))) for u, v in c['edges']}
            r = rejects(c, core, P, tag, {tag: st['cores']})
            res.setdefault('exp_shift', []).append(r)
            # core_swap (core matching): certificate k against core k+1
            j = (k + 1) % len(st['cores'])
            core = {frozenset((tuple(u), tuple(v))) for u, v in st['cores'][j]}
            c = json.loads(json.dumps(cert))
            c['source'] = dict(c['source'], core_index=j)
            r = rejects(c, core, P, tag, {tag: st['cores']})
            res.setdefault('core_swap', []).append(r)
    out = {kind: {'n': len(v), 'B2_rejected': sum(a for a, _ in v), 'B1_rejected': sum(b for _, b in v)}
           for kind, v in res.items()}
    print(json.dumps(out))
    with open(os.path.join(HERE, 'r2_mutation_controls.json'), 'w') as f:
        json.dump(out, f, indent=1)


if __name__ == '__main__':
    main()
