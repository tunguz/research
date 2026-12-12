"""All 265,356 pairs WITHOUT symmetry reduction (validates the symmetry-expanded graph).
HiGHS LP for line-only supports, SCS otherwise; part k of n by first word u mod n.
Usage: pairs_nosym.py k n"""
import json, sys, time, os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import e1lib as L
k, n = int(sys.argv[1]), int(sys.argv[2])
O = L.Oracle('SCS')
adj = [int(x, 16) for x in json.load(open('pairs_mine.json'))['adj']]
t0 = time.time()
inc = 0; tot = 0; mism = []
for u in range(k, L.NW, n):
    for v in range(u + 1, L.NW):
        E = L.ELIG[u] & L.ELIG[v]
        lpv = L.lp_value(E)
        if lpv > -1e-9:
            st = 'C'
        elif (E >> L.NL) == 0:
            st = 'I'
        else:
            val, _ = O.value(E)
            st = 'I' if val < -1e-6 else 'C'
        tot += 1
        inc += st == 'I'
        if (st == 'I') != bool((adj[u] >> v) & 1):
            mism.append((u, v))
out = dict(part=k, n=n, pairs=tot, incompatible=inc, mismatches_vs_symmetric_graph=len(mism), mism=mism[:20], time_s=round(time.time() - t0, 1))
print(json.dumps(out), flush=True)
json.dump(out, open('pairs_nosym_%d.json' % k, 'w'))
