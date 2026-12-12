"""k=5 shard of cert_exact.py (same exact rules E1/E2/E3; SDP only proposes H, exact check decides).
Usage: cert_exact_k5_shard.py SHARD NSHARDS OUT.json"""
import json, sys, time
from itertools import combinations, product
from scope_exact import build_library, bil, herm, iszero
from cert_exact import certificate

def main(shard, nsh, out):
    t0 = time.time()
    rays, bases = build_library(); n, nb = len(rays), len(bases)
    Zb = [[iszero(bil(rays[i], rays[j])) for j in range(n)] for i in range(n)]
    Hz = [[iszero(herm(rays[i], rays[j])) for j in range(n)] for i in range(n)]
    orth = [sum(1 << s for s in range(n) if Zb[r][s]) for r in range(n)]
    bobm = [[orth[b] for b in B] for B in bases]
    def survives_all(word):
        wm = 0
        for r in word: wm |= 1 << r
        return all((wm & B[0]) == 0 or (wm & B[1]) == 0 or (wm & B[2]) == 0 for B in bobm)
    cache = {}
    row = {"shard": shard, "nshards": nsh, "subsets": 0, "unblocked_by_library": [], "exact_universal": 0,
           "by_rule": {"E1": 0, "E2": 0, "E3": 0}, "no_exact_universal": []}
    for idx, S in enumerate(combinations(range(nb), 5)):
        if idx % nsh != shard: continue
        row["subsets"] += 1
        surv = [w for w in product(*[bases[z] for z in S]) if survives_all(w)]
        if not surv:
            row["unblocked_by_library"].append(list(S)); continue
        done = None
        for w in surv:
            d = sorted(set(w))
            if len(d) == 1: done = "E1"; break
            if len(d) == 2 and not Hz[d[0]][d[1]]: done = "E2"; break
        if done is None:
            for d in sorted({tuple(sorted(set(w))) for w in surv if len(set(w)) >= 3}, key=len):
                if certificate(d, rays, cache)[0]: done = "E3"; break
        if done: row["exact_universal"] += 1; row["by_rule"][done] += 1
        else: row["no_exact_universal"].append(list(S))
        if row["subsets"] % 2000 == 0:
            print("progress", row["subsets"], round(time.time() - t0), flush=True)
            json.dump(row, open(out, "w"))
    row["seconds"] = round(time.time() - t0, 1); row["cache_sets"] = len(cache)
    json.dump(row, open(out, "w"), indent=1)
    print("done", json.dumps({k: (v if not isinstance(v, list) else len(v)) for k, v in row.items()}), flush=True)

if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3])
