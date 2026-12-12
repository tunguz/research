#!/usr/bin/env python3
"""Fully independent B&B (verifier F1-1): same DFS as ind_cover.py, but the oracle starts EMPTY
(COVER_DROP=1) or weakened, and every heavy uncovered leaf set F is decided directly by my SOCP;
if it misses W_A with s* > DYN_MARGIN its 72 images are added to the oracle, else it is a GAP.
(Original ind_cover.py docstring follows.)
Independent completeness check (verifier F1-1), no symmetry-orbital tree.

Claim to check: every generator set S whose common hit set T(S) (restricted to
the 216 weighted words) has weight > 1 satisfies S subset pi(R) for some
generator set R that my own SOCP (ind_socp.py) confirmed to miss W_A, and some
pi in the 72-element group (W_A's word set is checked to be group-invariant,
so pi(R) also misses W_A).  Plain DFS over (forced F, excluded X):
  * prune if weight(T(F)) <= 1;
  * prune if All minus X lies inside an oracle set;
  * force g if H_g contains T(F) (closure) or if All minus X minus g lies inside an oracle set;
  * otherwise branch on a generator.
A leaf with F u X = All, heavy T(F) and F not covered is reported as a GAP.
Usage: ind_cover.py socp_results.jsonl track_nomeet.jsonl out.json [margin] [minutes]"""
import json, os, sys, time
import numpy as np
sys.setrecursionlimit(10000)
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from ind_setup import Config, REPS, DEN
from ind_socp import map_track, Builder

TRACK = os.path.join(HERE, '..', '..', '..', 'fourier', 'landscape')
socp_file, nomeet_file, outfile = sys.argv[1], sys.argv[2], sys.argv[3]
margin = float(sys.argv[4]) if len(sys.argv) > 4 else 1e-6
minutes = float(sys.argv[5]) if len(sys.argv) > 5 else 20.0
t0 = time.time()
C = Config()
G = C.symmetry_group(36)
assert len(G) == 72
cd = json.load(open(os.path.join(TRACK, 'uniform_bound_certificate_data.json')))
A = set(C.widx[tuple(w)] for w in cd['W_A_words'])
inv = all(set(int(s['word_perm'][i]) for i in A) == A for s in G)
print('W_A word set group-invariant:', inv, flush=True)
assert inv

# weighted words
wt = np.zeros(C.NW, dtype=np.int64)
orbits = []
for w, val in REPS:
    orb = sorted(set(int(s['word_perm'][C.widx[w]]) for s in G))
    orbits.append(orb); wt[orb] = val
Wt = [i for o in orbits for i in o]
sizes = [len(o) for o in orbits]
offs = np.cumsum([0] + sizes)
OM = [((1 << int(offs[k + 1])) - 1) ^ ((1 << int(offs[k])) - 1) for k in range(4)]
OV = [REPS[k][1] for k in range(4)]


def weight(T):
    return sum(v * (T & m).bit_count() for v, m in zip(OV, OM))


def tobits(b):
    x = 0
    for k in np.nonzero(b)[0]:
        x |= 1 << int(k)
    return x


H = [tobits(C.hit[g][Wt]) for g in range(C.ng)]
FULLW = (1 << len(Wt)) - 1
NG = C.ng
ALL = (1 << NG) - 1

# oracle: recorded sets confirmed by my SOCP (s* > margin, status Solved)
mp, bad = map_track(C, cd)
assert bad == 0
rec = [[mp[g] for g in json.loads(l)['gens']] for l in open(nomeet_file)]
res = {json.loads(l)['i']: json.loads(l) for l in open(socp_file)}
def accept(r):
    # Solved with s* > margin, or AlmostSolved with s* > 100*margin and primal/dual objectives within 1e-7
    if r['status'] == 'Solved':
        return r.get('s', 0) > margin
    if r['status'] == 'AlmostSolved':
        return r.get('s', 0) > 100 * margin and abs(r['obj_primal'] - r['obj_dual']) < 1e-7
    return False


conf = [i for i in range(len(rec)) if i in res and accept(res[i])]
DROP = float(os.environ.get('COVER_DROP', '0'))      # negative control: drop this fraction of oracle sets
if DROP > 0:
    rng = np.random.default_rng(int(os.environ.get('COVER_SEED', '1')))
    conf = [i for i in conf if rng.random() >= DROP]
    print('NEGATIVE CONTROL: dropped fraction', DROP, flush=True)
MAXGAPS = int(os.environ.get('COVER_MAXGAPS', '1000000'))
THR = int(os.environ.get('COVER_THRESH_NUM', str(DEN)))   # light iff weight_num <= THR (2088: weight<=1; 2435: weight<7/6)
print('recorded sets', len(rec), 'confirmed by my SOCP', len(conf), flush=True)
imgs = set()
for i in conf:
    for s in G:
        gp = s['gen_perm']
        m = 0
        for g in rec[i]:
            m |= 1 << int(gp[g])
        imgs.add(m)
imgs = sorted(imgs)
print('oracle images', len(imgs), flush=True)
M64 = (1 << 64) - 1
R_lo = np.array([m & M64 for m in imgs], dtype=np.uint64)
R_hi = np.array([m >> 64 for m in imgs], dtype=np.uint64)
DYN_MARGIN = float(os.environ.get('DYN_MARGIN', '1e-3'))
BD = Builder(C, [tuple(w) for w in cd['W_A_words']])
dyn_log = open(outfile + '.dyn.jsonl', 'w')
dstats = {'socp': 0, 'added_sets': 0, 'min_s_added': None}


def add_set(F):
    global R_lo, R_hi
    new = set()
    for s_ in G:
        gp = s_['gen_perm']
        m = 0
        x = F
        while x:
            low = x & -x
            m |= 1 << int(gp[low.bit_length() - 1])
            x ^= low
        new.add(m)
    new = sorted(new)
    R_lo = np.concatenate([R_lo, np.array([m & M64 for m in new], dtype=np.uint64)])
    R_hi = np.concatenate([R_hi, np.array([m >> 64 for m in new], dtype=np.uint64)])


def split(q):
    return np.uint64(q & M64), np.uint64(q >> 64)


def popc(a):
    return np.bitwise_count(a)


stats = {'nodes': 0, 'pruned_light': 0, 'pruned_covered': 0, 'gaps': [], 'max_depth': 0}
deadline = t0 + 60 * minutes


def dfs(F, X, rows, depth, wm):
    if time.time() > deadline:
        raise TimeoutError
    stats['nodes'] += 1
    if stats['nodes'] % 5000 == 0:
        print('progress nodes %d light %d covered %d depth %d t %.0f' % (stats['nodes'], stats['pruned_light'], stats['pruned_covered'], depth, time.time() - t0), flush=True)
    stats['max_depth'] = max(stats['max_depth'], depth)
    while True:
        T = FULLW
        x = F
        while x:
            low = x & -x
            T &= H[low.bit_length() - 1]
            x ^= low
        if weight(T) <= THR:
            stats['pruned_light'] += 1
            return
        changed = False
        # closure forcing
        for g in range(NG):
            b = 1 << g
            if not (F | X) & b and (H[g] & T) == T:
                F |= b; changed = True
        # restrict oracle rows to those containing F (include rows added since watermark)
        if R_lo.size > wm:
            rows = np.concatenate([rows, np.arange(wm, R_lo.size)])
            wm = R_lo.size
        flo, fhi = split(F)
        keep = ((R_lo[rows] & flo) == flo) & ((R_hi[rows] & fhi) == fhi)
        rows = rows[keep]
        Q = ALL & ~X
        qlo, qhi = split(Q)
        dlo = qlo & ~R_lo[rows]
        dhi = qhi & ~R_hi[rows]
        pc = popc(dlo) + popc(dhi)
        if rows.size and pc.min() == 0:
            stats['pruned_covered'] += 1
            return
        one = pc == 1
        if one.any():
            forced = int(np.bitwise_or.reduce(dlo[one])) | (int(np.bitwise_or.reduce(dhi[one])) << 64)
            forced &= ~F
            if forced:
                F |= forced; changed = True
        if not changed:
            break
    free = [g for g in range(NG) if not (F | X) >> g & 1]
    if not free:
        Fl = [g for g in range(NG) if F >> g & 1]
        r = BD.solve(Fl)
        dstats['socp'] += 1
        ok = (r['status'] == 'Solved' and r.get('s', 0) > DYN_MARGIN) or \
             (r['status'] == 'AlmostSolved' and r.get('s', 0) > 10 * DYN_MARGIN and abs(r['obj_primal'] - r['obj_dual']) < 1e-7)
        dyn_log.write(json.dumps({'F': Fl, 'weight_num': weight(T), 'status': r['status'], 's': r.get('s'),
                                  'obj_dual': r['obj_dual'], 'accepted': bool(ok)}) + '\n'); dyn_log.flush()
        if ok:
            add_set(F)
            dstats['added_sets'] += 1
            dstats['min_s_added'] = r['s'] if dstats['min_s_added'] is None else min(dstats['min_s_added'], r['s'])
            if dstats['added_sets'] % 100 == 0:
                print('dyn added', dstats['added_sets'], 'min s', dstats['min_s_added'], 'nodes', stats['nodes'], 't %.0f' % (time.time() - t0), flush=True)
            return
        stats['gaps'].append({'F': Fl, 'weight_num': weight(T), 's': r.get('s'), 'status': r['status']})
        print('GAP', stats['gaps'][-1], flush=True)
        if len(stats['gaps']) >= MAXGAPS:
            raise TimeoutError
        return
    # branching: prefer g making the include-child light; tie-break: g in fewest oracle rows
    best = None
    for g in free:
        wA = weight(T & H[g])
        lo, hi = split(1 << g)
        cnt = int(np.count_nonzero(((R_lo[rows] & lo) | (R_hi[rows] & hi)) != 0)) if rows.size else 0
        key = (wA > DEN, wA if wA > DEN else 0, cnt)
        if best is None or key < best[0]:
            best = (key, g)
    g = best[1]
    dfs(F | (1 << g), X, rows, depth + 1, wm)
    dfs(F, X | (1 << g), rows, depth + 1, wm)


status = 'complete'
try:
    dfs(0, 0, np.arange(len(imgs)), 0, len(imgs))
except TimeoutError:
    status = 'stopped (timeout or gap cap)'
out = {'status': status, 'nodes': stats['nodes'], 'pruned_light': stats['pruned_light'],
       'pruned_covered': stats['pruned_covered'], 'n_gaps': len(stats['gaps']), 'gaps': stats['gaps'][:50],
       'max_depth': stats['max_depth'], 'oracle_sets_confirmed': len(conf), 'oracle_sets_recorded': len(rec),
       'oracle_images': len(imgs), 'margin': margin, 'threshold': 'heavy iff weight_num > %d (of 2088)' % THR,
       'time_s': time.time() - t0, 'dyn': dstats, 'dyn_margin': DYN_MARGIN}
json.dump(out, open(outfile, 'w'), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != 'gaps'}, indent=1))
