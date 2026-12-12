"""All 265,356 word pairs: jointly excludable at G = I?  Own oracle (HiGHS LP for line-only
decisions, SCS SOCP when planes are eligible, Clarabel second opinion on borderline values).
Pairs reduced by the 36 verified symmetries."""
import json, time, itertools, numpy as np
import e1lib as L
t0 = time.time()
perms = json.load(open('sym_perms.json'))['perms']
NW = L.NW
key_of = {}
reps = []
orbit_size = []
for u in range(NW):
    for v in range(u + 1, NW):
        if (u, v) in key_of:
            continue
        imgs = set()
        for p in perms:
            a, b = p[u], p[v]
            imgs.add((a, b) if a < b else (b, a))
        k = len(reps)
        for q in imgs:
            key_of[q] = k
        reps.append((u, v))
        orbit_size.append(len(imgs))
print('pair orbits', len(reps), 'total pairs', sum(orbit_size), '%.1fs' % (time.time() - t0), flush=True)
O = L.Oracle('SCS')
status = []
stats = dict(lp_feasible=0, lp_infeasible_noplane=0, sdp=0, sdp_feasible=0, sdp_infeasible=0, borderline=0, lp_sdp_disagree=0)
border = []
for k, (u, v) in enumerate(reps):
    E = L.ELIG[u] & L.ELIG[v]
    has_plane = (E >> L.NL) != 0
    lpv = L.lp_value(E)
    sdpv, h = O.value(E)
    # consistency: lines-only LP feasible must imply SDP feasible; LP infeasible + no plane => SDP infeasible
    if lpv > -1e-9:
        stats['lp_feasible'] += 1
        st = 'C'
        if sdpv < -1e-6:
            stats['lp_sdp_disagree'] += 1
    elif not has_plane:
        stats['lp_infeasible_noplane'] += 1
        st = 'I'
        if sdpv > -1e-6:
            stats['lp_sdp_disagree'] += 1
    else:
        stats['sdp'] += 1
        if sdpv < -1e-5:
            st = 'I'; stats['sdp_infeasible'] += 1
        elif sdpv > -1e-8:
            st = 'C'; stats['sdp_feasible'] += 1
        else:
            v2, _ = O.value(E, solver='CLARABEL')
            border.append((u, v, sdpv, v2))
            stats['borderline'] += 1
            st = 'I' if v2 < -1e-6 else 'C'
    status.append(st)
inc = sum(s for s, st in zip(orbit_size, status) if st == 'I')
com = sum(s for s, st in zip(orbit_size, status) if st == 'C')
print('incompatible pairs', inc, 'compatible', com, stats, 'borderline', border[:10], '%.1fs' % (time.time() - t0), flush=True)
# adjacency of incompatibility graph
adj = [0] * NW
for (u, v), k in key_of.items():
    if status[k] == 'I':
        adj[u] |= 1 << v
        adj[v] |= 1 << u
deg = [bin(a).count('1') for a in adj]
print('degree min/mean/max', min(deg), sum(deg) / NW, max(deg))
# compare with the track's graph (input only)
tr = json.load(open('../../../e57/unresolved/pairs_graph.json'))
tadj = [int(x, 16) for x in tr['adj']]
diff = sum(bin(a ^ b).count('1') for a, b in zip(adj, tadj)) // 2
print('track graph: incompatible', tr['incompatible'], 'edge differences vs mine', diff)
json.dump({'adj': [hex(a) for a in adj], 'incompatible': inc, 'compatible': com, 'pair_orbits': len(reps), 'stats': stats,
           'borderline': border, 'diff_vs_track': diff, 'deg': [min(deg), sum(deg) / NW, max(deg)]}, open('pairs_mine.json', 'w'))
# tight frames from four rays of four distinct bases
tf = []
for xs in itertools.combinations(range(6), 4):
    for js in itertools.product(range(3), repeat=4):
        E = sum(1 << (3 * x + j) for x, j in zip(xs, js))      # line ids 0..17 are the Alice rays (ray id 3x+j)
        ok, res, c = L.lp_primal(E)
        if ok and res < 1e-9:
            tf.append((xs, js, [round(float(t), 6) for t in c]))
print('four-ray tight frames (rays of 4 distinct bases):', len(tf), tf[:3])
# check lines 0..17 are the rays in order
assert all(abs(abs(np.vdot(L.LINES[r], L.RV[r])) - 1) < 1e-12 for r in range(18))
if tf:
    xs, js, c = tf[0]
    T = 0
    for i, w in enumerate(L.WORDS):
        if all(w[x] != j for x, j in zip(xs, js)):
            T |= 1 << i
    E = L.gens_of(T)
    print('tight-frame T size', bin(T).count('1'), 'eligible gens', L.bits(E), 'SDP value', O.value(E)[0])
print('done %.1fs' % (time.time() - t0))
