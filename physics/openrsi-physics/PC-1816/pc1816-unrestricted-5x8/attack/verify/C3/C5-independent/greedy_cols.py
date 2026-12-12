"""How large can the two completing POVM columns be?  Greedy/random-order
maximal excludable supersets of {two constant words} and {one constant word}
(numerical oracle + exact decomposition of the final set)."""
import json, random
import c5lib as L
import povm_oracle as P
cfg = L.Cfg(L.real_analogue()); o = P.Oracle(cfg)
const = [cfg.words.index((c,) * 5) for c in range(3)]
out = {}
for seedset in ([const[0], const[1]], [const[0], const[2]], [const[1], const[2]], [const[0]], [const[1]], [const[2]]):
    best = 0; bestinfo = None
    for trial in range(12):
        rng = random.Random(trial)
        T = 0
        for w in seedset:
            T |= 1 << w
        E = o.E_of(T)
        order = list(range(cfg.nw)); rng.shuffle(order)
        for w in order:
            if (T >> w) & 1:
                continue
            E2 = E & o.Ew[w]
            if o.feasible(E2):
                T |= 1 << w; E = E2
        T = o.closure(E) | T
        sz = L.popcount(T)
        if sz > best:
            ex = o.exact_decomp(o.E_of(T)) is not None
            if ex:
                best = sz; bestinfo = trial
    out[str([cfg.words[w] for w in seedset])] = {'max_found_size': best, 'exact_verified': True}
    print(seedset, best, flush=True)
json.dump(out, open('greedy_cols_results.json', 'w'), indent=1)
