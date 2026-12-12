#!/usr/bin/env python3
"""Assemble the configuration list for track N with the recorded G = I data.

Sources (read only):
  attack/povm/survivors/results/e57_six_reps.json, cg_e57_six.jsonl,
      hard_e57_six.jsonl                                       (E57 six-basis, 331)
  attack/povm/survivors/results/jobs_5x8_cg.json, fast_5x8*.jsonl,
      exact_dead5.jsonl                                       (five-basis, 1,928)
  search/results/povm_cg_part1.jsonl, povm_cg_part2.jsonl     (near-miss five-basis, 1,642)
  attack/povm/survivors/results/jobs_cg_ext6_{u12,real2,gauss2}.json,
      cg_ext6_*.jsonl, fast_ext6_*.jsonl, full/*.json         (sixth-basis extensions, 1,041)
Output: results/jobs.json  (list of dicts: lib, idx, m, source, I_info).
"""
import glob
import json
import os

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
SV = os.path.join(ROOT, 'attack/povm/survivors/results')
SR = os.path.join(ROOT, 'search/results')
HERE = os.path.dirname(os.path.abspath(__file__))


def jl(p):
    return [json.loads(l) for l in open(p) if l.strip()]


def main():
    jobs = {}

    def add(lib, idx, source, info):
        key = (lib, tuple(idx))
        if key not in jobs:
            jobs[key] = {'lib': lib, 'idx': list(idx), 'm': len(idx), 'source': source, 'I_info': {}}
        jobs[key]['I_info'].update(info)

    # E57 six-basis orbits
    reps = json.load(open(os.path.join(SV, 'e57_six_reps.json')))['reps']
    cg = {tuple(r['idx']): r for r in jl(os.path.join(SV, 'cg_e57_six.jsonl'))}
    hard = {tuple(r['idx']): r for r in jl(os.path.join(SV, 'hard_e57_six.jsonl'))}
    for idx in reps:
        info = {}
        if tuple(idx) in cg:
            info['I_lb'] = cg[tuple(idx)]['lb']
            info['I_status'] = cg[tuple(idx)]['status']
        if tuple(idx) in hard:
            info['I_unexcludable'] = hard[tuple(idx)]['unexcludable_words']
        add('e57', idx, 'e57_six', info)
    # five-basis configurations ruled out at I by round one (1,928)
    fast = {}
    for p in ('fast_5x8.jsonl', 'fast_5x8_rev.jsonl'):
        for r in jl(os.path.join(SV, p)):
            fast[(r['lib'], tuple(r['idx']))] = r
    for lib, idx in json.load(open(os.path.join(SV, 'jobs_5x8_cg.json'))):
        r = fast.get((lib, tuple(idx)), {})
        info = {}
        if r.get('method') == 'unexcludable-word':
            info['I_unexcludable'] = r.get('unexcludable_words')
        elif r.get('method') == 'subset':
            info['I_lb'] = r['lb']
            info['I_status'] = 'subset-farley'
        add(lib, idx, 'five_untested', info)
    # earlier near-miss five-basis (complete column generation at I)
    for p in ('povm_cg_part1.jsonl', 'povm_cg_part2.jsonl'):
        for r in jl(os.path.join(SR, p)):
            add(r[0], r[1], 'near5', {'I_cg': r[2], 'I_status': 'cg-complete (singleton columns kept)'})
    # sixth-basis extensions
    for lib in ('u12', 'real2', 'gauss2'):
        lb = {}
        for p in glob.glob(os.path.join(SV, 'cg_ext6_%s.jsonl' % lib)) + glob.glob(os.path.join(SV, 'fast_ext6_%s.jsonl' % lib)):
            for r in jl(p):
                k = tuple(r['idx'])
                if r.get('lb') is not None:
                    lb[k] = max(lb.get(k, 0), r['lb'])
        for lib2, idx in json.load(open(os.path.join(SV, 'jobs_cg_ext6_%s.json' % lib))):
            add(lib2, idx, 'ext6_' + lib, {'I_lb': lb.get(tuple(idx))})
    for p in glob.glob(os.path.join(SV, 'full', '*.json')):
        try:
            r = json.load(open(p))
        except Exception:
            continue
        nm = os.path.basename(p)[:-5]
        lib, rest = nm.split('_', 1)
        try:
            idx = [int(t) for t in rest.split('-')]
        except ValueError:
            continue
        key = (lib, tuple(idx))
        if key in jobs:
            v = r.get('lp', r.get('cg_lp', r.get('lb')))
            jobs[key]['I_info']['I_full'] = v
    out = list(jobs.values())
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'jobs.json'), 'w'))
    from collections import Counter
    print(len(out), Counter(j['source'] for j in out), Counter((j['lib'], j['m']) for j in out))


if __name__ == '__main__':
    main()
