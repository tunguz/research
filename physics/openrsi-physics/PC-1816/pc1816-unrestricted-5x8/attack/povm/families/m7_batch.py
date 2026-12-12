#!/usr/bin/env python3
"""For a list of configurations: words not excludable at G = I (cone SDPs);
if none, Farley-bound column generation (cg_farley.run) at G = I, then an
integer cover over the generated columns.  Writes data/m7_batch_<k>.jsonl."""
import json
import os
import sys
import time
import warnings

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fam_common as FC  # noqa: E402
import run_eval as RE  # noqa: E402
import cg_farley as CF  # noqa: E402

warnings.filterwarnings('ignore')


def main():
    import povm_check as PC
    cfgfile, part, nparts = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    prefix = sys.argv[4]
    minutes = float(sys.argv[5]) if len(sys.argv) > 5 else 4
    cfgs = [c for c in json.load(open(cfgfile)) if c['name'].startswith(prefix)]
    cfgs = cfgs[part::nparts]
    outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'm7_batch_%s_%d.jsonl' % (prefix.replace(':', '_').replace('|', '-'), part))
    done = set()
    if os.path.exists(outp):
        done = {json.loads(l)['name'] for l in open(outp)}
    for c in cfgs:
        if c['name'] in done:
            continue
        t = time.time()
        al = FC.distinct_bases(RE.to_alice(c['alice']))
        C = FC.Config(al)
        cone = PC.Cone(C, None)
        exc = RE.word_excludable(C, cone)
        unexc = len(C.words) - FC.popcount(exc)
        rec = {'name': c['name'], 'm': C.m, 'target': RE.target_for(C.m), 'unexcludable_at_I': unexc}
        if unexc == 0:
            res = CF.run(al, None, node_budget=3000, max_iter=3000, minutes=minutes)
            cols = res.pop('int_cols', None)
            rec.update({k: v for k, v in res.items() if k != 'hist'})
            rec['iters'] = len(res['hist'])
            rec['last_restricted_lp'] = res['hist'][-1]['restricted_lp']
            if cols is not None:
                k, sol = FC.milp_min_cover(cols, len(C.words), time_limit=60)
                rec['int_upper'] = k
        rec['time'] = round(time.time() - t, 1)
        print(json.dumps(rec), flush=True)
        with open(outp, 'a') as f:
            f.write(json.dumps(rec) + '\n')


if __name__ == '__main__':
    main()
