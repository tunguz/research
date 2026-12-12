"""Largest single-POVM-excludable word set at G = I, own exhaustive method (different from the
track's best-first certificate branching): enumerate ALL closed generator sets E (E = gens_of(T_of(E)))
with support |T_of(E)| >= 144 by LCM (prefix-preserving closure extension).  Feasibility
(I in cone(E)) is monotone in E, so 'no excludable set of size >= 145' follows if every closed E that
is maximal among closed sets of support >= 145 is infeasible.  Positive control: maximal closed sets
of support exactly 144 that are feasible (the tight frames).
Usage: umax.py [time_limit_s]"""
import json, sys, time
import e1lib as L
TL = float(sys.argv[1]) if len(sys.argv) > 1 else 1500
NG, NL = L.NG, L.NL
HIT = L.HIT
NOTHIT = [((1 << L.NW) - 1) & ~h for h in HIT]
ALLW = (1 << L.NW) - 1

def closure(T):
    E = 0
    for g in range(NG):
        if not (T & NOTHIT[g]):
            E |= 1 << g
    return E

O = L.Oracle('SCS')
t0 = time.time()
stats = dict(closed=0, closed_ge145=0, maximal145=0, maximal145_feasible=0, maximal144=0, maximal144_feasible=0, sdp=0)
feas145 = []
feas144 = []
best_feasible = 0
timed_out = False
pc = int.bit_count

def feasible(E):
    stats['sdp'] += 1
    if (E >> NL) == 0:
        v = L.lp_value(E)
    else:
        v, _ = O.value(E)
    return v > -1e-7, v

minv = [0.0]
def rec(E, T, core, sup):
    global timed_out, best_feasible
    if timed_out:
        return
    stats['closed'] += 1
    if stats['closed'] % 50000 == 0:
        print(json.dumps(stats), 'best_feasible', best_feasible, '%.0fs' % (time.time() - t0), flush=True)
        if time.time() - t0 > TL:
            timed_out = True
            return
    # maximality tests (over all generators outside E)
    max145 = sup >= 145
    max144 = True
    for g in range(NG):
        if (E >> g) & 1:
            continue
        s2 = pc(T & HIT[g])
        if s2 >= 144:
            max144 = False
        if s2 >= 145:
            max145 = False
    if sup >= 145:
        stats['closed_ge145'] += 1
    if max145:
        stats['maximal145'] += 1
        ok, v = feasible(E)
        minv[0] = max(minv[0], v) if stats['maximal145'] == 1 else max(minv[0], v)
        if ok:
            stats['maximal145_feasible'] += 1
            feas145.append((hex(E), sup, v))
            best_feasible = max(best_feasible, sup)
    if max144 and sup == 144:
        stats['maximal144'] += 1
        ok, v = feasible(E)
        if ok:
            stats['maximal144_feasible'] += 1
            feas144.append((hex(E), sup))
            best_feasible = max(best_feasible, sup)
    for j in range(core + 1, NG):
        if (E >> j) & 1:
            continue
        T2 = T & HIT[j]
        s2 = pc(T2)
        if s2 < 144:
            continue
        E2 = closure(T2)
        low = (1 << j) - 1
        if (E2 & low) != (E & low):
            continue
        rec(E2, T2, j, s2)

E0 = closure(ALLW)
rec(E0, ALLW, -1, L.NW)
res = dict(stats=stats, complete=not timed_out, time_s=round(time.time() - t0, 1),
           max_value_over_maximal145=minv[0], feasible_maximal145=feas145[:20], feasible_maximal144=feas144[:20],
           n_feasible_maximal144=len(feas144))
print(json.dumps(res), flush=True)
json.dump(res, open('umax.json', 'w'), indent=1)
