"""Sanity check of the LCM enumeration: compare with a naive BFS closure enumeration (all closed
generator sets with support >= S) for thresholds where the naive method is feasible."""
import json, time
import e1lib as L
NG, HIT = L.NG, L.HIT
ALLW = (1 << L.NW) - 1
NOTHIT = [ALLW & ~h for h in HIT]
pc = int.bit_count
def closure(T):
    E = 0
    for g in range(NG):
        if not (T & NOTHIT[g]):
            E |= 1 << g
    return E
out = {}
for S in (300, 220, 190):
    t0 = time.time()
    # LCM
    cnt = [0]
    lcm_sets = set()
    def rec(E, T, core):
        cnt[0] += 1; lcm_sets.add(E)
        for k in range(core + 1, NG):
            if (E >> k) & 1: continue
            T2 = T & HIT[k]
            if pc(T2) < S: continue
            E2 = closure(T2)
            low = (1 << k) - 1
            if (E2 & low) != (E & low): continue
            rec(E2, T2, k)
    rec(closure(ALLW), ALLW, -1)
    # naive BFS
    seen = {closure(ALLW): ALLW}
    frontier = list(seen.items())
    while frontier:
        nf = []
        for E, T in frontier:
            for g in range(NG):
                if (E >> g) & 1: continue
                T2 = T & HIT[g]
                if pc(T2) < S: continue
                E2 = closure(T2)
                if E2 not in seen:
                    seen[E2] = T2; nf.append((E2, T2))
        frontier = nf
    out[S] = dict(lcm=cnt[0], lcm_distinct=len(lcm_sets), naive=len(seen), equal=(lcm_sets == set(seen)), time_s=round(time.time() - t0, 1))
    print(S, out[S], flush=True)
json.dump(out, open('lcm_sanity.json', 'w'), indent=1)
