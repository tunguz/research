#!/usr/bin/env python3
"""Independent exhaustive re-check of claim C4 (P = 3 Alice settings) in the coincident-ray
steered-basis model.  Written from the model's DEFINITION (class-level credited exclusions),
not from the track's CNF.  No SAT solver, no code from the track.

Search space (every assignment the track's rule set allows, plus nothing assumed beyond it):
  * C : a partition of the 9 vertices (x,i) into coincidence classes with at most one vertex per
        setting (Q2, Q3), such that between two settings the number of coincident pairs is 0, 1
        or 3 (Q5).  One representative per orbit of the 1296-element relabelling group is used
        (the rules, the core orbit and coverage are relabelling-invariant).  Option --no-q5
        drops Q5 (more permissive).
  * E : a set of cross-setting vertex pairs (edge variables e(u,v)).  Pairs inside one class are
        false (Q1).  Q4 ties e(u,w) and e(v,w) when u~v and w lies in a third setting; tied pairs
        form one atom.  Q6 (crossed consistency) is NOT imposed, so this is at least as
        permissive as the track's CNF on edges.
  * forbidden edge subsets (downward-closed constraints for fixed C):
        R2  : u adjacent to all three vertices of another setting;
        R1' : 4-cycle a-b-c-d (consecutive vertices in different settings) unless a~c or b~d;
        R3' : hexagon between settings x,y with matching pi unless x_i ~ y_pi(i) for all i;
        CORE: the 162 distinct relabelled images of the 5-edge core (optional, --no-core).
Coverage (unlimited Bob settings, so every valid group is available), class semantics:
  recorded(A,B) iff some a in A, b in B (different settings) have e(a,b).
  T1(u) excludes W iff class(u) meets W and class(u) is recorded-orthogonal to the class of some
  vertex of W; T2(u,v) is dominated by T1; T3(p,q,r) (distinct, pairwise recorded-orthogonal
  classes) excludes W iff each of p,q,r is recorded-orthogonal to the class of some vertex of W.
Coverage is monotone in E, so branch-and-bound with the bound "E plus every undecided atom that
is individually compatible with E" is exact.
"""
import argparse
import itertools
import json
import os
import sys
import time

P = 3
NV = 9
S = [x for x in range(P) for _ in range(3)]


def vtx(x, i):
    return 3 * x + i


CROSS = [(a, b) for a in range(NV) for b in range(a + 1, NV) if S[a] != S[b]]
NP = len(CROSS)
PID = {}
for _k, (_a, _b) in enumerate(CROSS):
    PID[(_a, _b)] = _k
    PID[(_b, _a)] = _k

# relabelling group: permutation of settings and of the three outcomes inside each setting
GROUP = []
for sig in itertools.permutations(range(3)):
    for pis in itertools.product(itertools.permutations(range(3)), repeat=3):
        GROUP.append(tuple(vtx(sig[x], pis[x][i]) for x in range(3) for i in range(3)))
assert len(GROUP) == 1296 and len(set(GROUP)) == 1296


def pmask(pairs):
    m = 0
    for a, b in pairs:
        m |= 1 << PID[(a, b)]
    return m


CORE = [((0, 0), (2, 2)), ((0, 1), (2, 2)), ((0, 2), (1, 0)), ((0, 2), (1, 2)), ((1, 1), (2, 2))]
CORE_V = [(vtx(*u), vtx(*w)) for u, w in CORE]
CORE_IMAGES = sorted({pmask([(g[a], g[b]) for a, b in CORE_V]) for g in GROUP})

WORDS = [(vtx(0, t0), vtx(1, t1), vtx(2, t2)) for t0 in range(3) for t1 in range(3) for t2 in range(3)]

# all 4-cycles (vertex level, consecutive vertices in different settings), deduplicated by edge set
CYCLES = {}
for a, b, c, d in itertools.permutations(range(NV), 4):
    if S[a] != S[b] and S[b] != S[c] and S[c] != S[d] and S[d] != S[a]:
        m = pmask([(a, b), (b, c), (c, d), (d, a)])
        CYCLES.setdefault(m, (a, b, c, d))
CYCLES = sorted(CYCLES.items())

HEXES = []
for x, y in itertools.combinations(range(P), 2):
    for perm in itertools.permutations(range(3)):
        m = pmask([(vtx(x, i), vtx(y, j)) for i in range(3) for j in range(3) if j != perm[i]])
        HEXES.append((m, [(vtx(x, i), vtx(y, perm[i])) for i in range(3)]))

R2SETS = []
for v in range(NV):
    for y in range(P):
        if y != S[v]:
            R2SETS.append(pmask([(v, vtx(y, j)) for j in range(3)]))


def bits(m):
    while m:
        low = m & -m
        yield low.bit_length() - 1
        m ^= low


def partitions():
    out = []

    def rec(assigned, blocks):
        free = [v for v in range(NV) if v not in assigned]
        if not free:
            out.append(tuple(sorted(tuple(sorted(b)) for b in blocks)))
            return
        v = free[0]
        by_set = {}
        for w in free[1:]:
            if S[w] != S[v]:
                by_set.setdefault(S[w], []).append(w)
        keys = sorted(by_set)
        for choice in itertools.product(*[[None] + by_set[k] for k in keys]):
            blk = [v] + [w for w in choice if w is not None]
            rec(assigned | set(blk), blocks + [blk])

    rec(set(), [])
    return out


def q5_ok(part):
    cls = class_of(part)
    for x, y in itertools.combinations(range(P), 2):
        n = sum(1 for i in range(3) for j in range(3) if cls[vtx(x, i)] == cls[vtx(y, j)])
        if n == 2:
            return False
    return True


def class_of(part):
    cls = [None] * NV
    for k, b in enumerate(part):
        for v in b:
            cls[v] = k
    return cls


def canon(part):
    best = None
    for g in GROUP:
        img = tuple(sorted(tuple(sorted(g[v] for v in b)) for b in part))
        if best is None or img < best:
            best = img
    return best


class Instance:
    def __init__(self, part, use_core=True, use_r1=True, use_r3=True):
        self.part = part
        self.cls = cls = class_of(part)
        self.ncls = len(part)
        inside = [k for k, (a, b) in enumerate(CROSS) if cls[a] == cls[b]]
        self.inside_mask = sum(1 << k for k in inside)
        # Q4 atoms
        parent = list(range(NP))

        def find(k):
            while parent[k] != k:
                parent[k] = parent[parent[k]]
                k = parent[k]
            return k

        for u in range(NV):
            for v in range(NV):
                if u < v and S[u] != S[v] and cls[u] == cls[v]:
                    for w in range(NV):
                        if S[w] not in (S[u], S[v]):
                            ka, kb = PID[(u, w)], PID[(v, w)]
                            ra, rb = find(ka), find(kb)
                            if ra != rb:
                                parent[ra] = rb
        groups = {}
        for k in range(NP):
            groups.setdefault(find(k), []).append(k)
        atoms = []
        for g in groups.values():
            ins = [k in inside for k in g]
            assert all(ins) or not any(ins), 'Q4 ties an inside pair to an outside pair'
            if not ins[0]:
                atoms.append(sum(1 << k for k in g))
        self.atoms = atoms
        # forbidden edge subsets for this C
        forb = list(R2SETS)
        if use_r1:
            for m, (a, b, c, d) in CYCLES:
                if not (cls[a] == cls[c] or cls[b] == cls[d]):
                    forb.append(m)
        if use_r3:
            for m, matched in HEXES:
                if not all(cls[p] == cls[q] for p, q in matched):
                    forb.append(m)
        if use_core:
            forb.extend(CORE_IMAGES)
        forb = sorted({f for f in forb if not (f & self.inside_mask)})
        self.forb = forb
        self.forb_touch = [[f for f in forb if f & at] for at in atoms]
        self.word_cls = []
        for w in WORDS:
            m = 0
            for v in w:
                m |= 1 << cls[v]
            self.word_cls.append(m)
        self.nodes = 0

    def compatible(self, E, k):
        newE = E | self.atoms[k]
        for f in self.forb_touch[k]:
            if f & newE == f:
                return False
        return True

    def recmask(self, E):
        cls = self.cls
        rm = [0] * self.ncls
        for k in bits(E):
            a, b = CROSS[k]
            A, B = cls[a], cls[b]
            rm[A] |= 1 << B
            rm[B] |= 1 << A
        return rm

    def word_excluded(self, rm, Wc):
        N = 0
        for A in bits(Wc):
            if rm[A] & Wc:
                return 'T1'
            N |= rm[A]
        for A in bits(N):
            nA = rm[A] & N & ~((2 << A) - 1)
            for B in bits(nA):
                if rm[B] & nA & ~((2 << B) - 1):
                    return 'T3'
        return None

    def covers(self, E):
        rm = self.recmask(E)
        for Wc in self.word_cls:
            if self.word_excluded(rm, Wc) is None:
                return False
        return True

    def search(self, max_solutions=1, node_cap=None):
        sols = []
        n = len(self.atoms)
        start = [k for k in range(n) if self.compatible(0, k)]

        def rec(E, cand):
            self.nodes += 1
            if node_cap is not None and self.nodes > node_cap:
                raise RuntimeError('node cap')
            ub = E
            for k in cand:
                ub |= self.atoms[k]
            if not self.covers(ub):
                return
            if not cand:
                sols.append(E)
                if len(sols) >= max_solutions:
                    raise StopIteration
                return
            k, rest = cand[0], cand[1:]
            E2 = E | self.atoms[k]
            rec(E2, [j for j in rest if self.compatible(E2, j)])
            rec(E, rest)

        try:
            rec(0, start)
        except StopIteration:
            pass
        return sols


def describe(E):
    out = []
    for k in bits(E):
        a, b = CROSS[k]
        out.append([[S[a], a % 3], [S[b], b % 3]])
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--no-core', action='store_true')
    ap.add_argument('--no-q5', action='store_true')
    ap.add_argument('--no-r1', action='store_true')
    ap.add_argument('--no-r3', action='store_true')
    ap.add_argument('--max-solutions', type=int, default=1)
    ap.add_argument('--no-orbit', action='store_true', help='run every partition, no orbit reduction')
    ap.add_argument('--out', default=None)
    args = ap.parse_args()
    t0 = time.time()
    parts = partitions()
    nparts = len(parts)
    if not args.no_q5:
        parts = [p for p in parts if q5_ok(p)]
    reps = sorted(set(parts)) if args.no_orbit else sorted({canon(p) for p in parts})
    print(f'partitions {nparts}, after Q5 filter {len(parts)}, orbit reps {len(reps)}; '
          f'core images {len(CORE_IMAGES)}; 4-cycles {len(CYCLES)}; {time.time()-t0:.1f}s', flush=True)
    res = {'core_images': len(CORE_IMAGES), 'partitions_total': nparts, 'partitions_used': len(parts),
           'orbit_reps': len(reps), 'options': vars(args), 'per_rep': [], 'solutions': []}
    total_nodes = 0
    for idx, part in enumerate(reps):
        inst = Instance(part, use_core=not args.no_core, use_r1=not args.no_r1, use_r3=not args.no_r3)
        sols = inst.search(max_solutions=args.max_solutions)
        total_nodes += inst.nodes
        nontriv = [list(b) for b in part if len(b) > 1]
        res['per_rep'].append({'classes': nontriv, 'atoms': len(inst.atoms), 'forbidden': len(inst.forb),
                               'nodes': inst.nodes, 'covers_found': len(sols)})
        for E in sols:
            res['solutions'].append({'classes': nontriv, 'E': describe(E),
                                     'contains_core_image': any(f & E == f for f in CORE_IMAGES)})
        if idx % 50 == 0 or sols:
            print(f'rep {idx}/{len(reps)} classes={nontriv} atoms={len(inst.atoms)} nodes={inst.nodes} '
                  f'sols={len(sols)} t={time.time()-t0:.1f}s', flush=True)
    res['total_nodes'] = total_nodes
    res['reps_with_cover'] = sum(1 for r in res['per_rep'] if r['covers_found'])
    res['elapsed_s'] = time.time() - t0
    print(f"done: reps with a cover {res['reps_with_cover']}/{len(reps)}, nodes {total_nodes}, "
          f"{res['elapsed_s']:.1f}s", flush=True)
    if args.out:
        with open(args.out, 'w') as fh:
            json.dump(res, fh, indent=1)


if __name__ == '__main__':
    main()
