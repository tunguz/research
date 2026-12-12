#!/usr/bin/env python3
"""C7 audit, part 6 (provenance): e57_seven.py and hard_configs.py were
modified at 20:01:24, ~9 min after the first e57_seven run started (19:52:31;
workers with maxtasksperchild=10 keep the module version they imported).
The 40 records finished before 20:01:24 were therefore produced by an
unarchived code version.  Re-run a sample of them with the CURRENT code
(e57_seven.job, same seed and parameters) and compare with the archive."""
import json, os, sys, time, warnings
warnings.filterwarnings('ignore')
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)
os.chdir(SURV)

if __name__ == '__main__':
    import e57_seven as E
    idxs = json.loads(open(sys.argv[1]).read())
    arch = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(os.path.join(SURV, 'results', 'e57_seven.jsonl'))}
    out = []
    outp = sys.argv[2]
    for idx in idxs:
        r = E.job((tuple(idx), (250, 400, 700), 6.0))
        a = arch[tuple(idx)]
        st = [[u, float(v)] for u, v in r['subset_tries']]
        match = bool(abs(float(r["lb"]) - float(a["lb"])) < 1e-9 and st == [[u, float(v)] for u, v in a["subset_tries"]])
        rec = {'idx': idx, 'lb_now': float(r['lb']), 'lb_arch': a['lb'], 'tries_now': st, 'tries_arch': a['subset_tries'],
               'match': match, 'err': r['err'], 'time': r['time']}
        print(json.dumps(rec), flush=True)
        out.append(rec)
        json.dump(out, open(outp, 'w'), indent=1)
    print('DONE matched %d of %d' % (sum(o['match'] for o in out), len(out)), flush=True)
