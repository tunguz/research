#!/usr/bin/env python3
"""Shared helpers for track M1 (exact 5x8 loop of the steered-basis model).

Imports the archived tools read-only (nothing outside this folder is modified):
  nonmax/graph_sat.py, symbreak.py, cegar.py (minimize, covers, images, compress, canon), embed.py,
  nonmax/real3.py, realize.py (numerical realizer, check_game),
  attack/exact/certify/exact_engine.py (B1 exact engine), check_certificates.py (B1 standalone checker),
  attack/state/cores/region_real.py (region-restricted realizer).
"""
import itertools
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))      # pc1816-unrestricted-5x8
NONMAX = os.path.join(ROOT, 'nonmax')
CERTIFY = os.path.join(ROOT, 'attack', 'exact', 'certify')
REGION = os.path.join(ROOT, 'attack', 'state', 'cores')
for p in (REGION, CERTIFY, NONMAX, HERE):
    if p not in sys.path:
        sys.path.insert(0, p)

SMAX_NUM = 7.0


def init_worker(smax=SMAX_NUM):
    os.environ.setdefault('OMP_NUM_THREADS', '1')
    os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
    os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
    for p in (REGION, CERTIFY, NONMAX, HERE):
        if p not in sys.path:
            sys.path.insert(0, p)
    import real3
    real3.SMAX = float(smax)


def set_parent_smax(smax=SMAX_NUM):
    import real3
    real3.SMAX = float(smax)


def canon_edges(edges):
    out = []
    for u, v in edges:
        u, v = tuple(u), tuple(v)
        out.append((u, v) if u < v else (v, u))
    return sorted(set(out))


def edges_json(edges):
    return [[list(u), list(v)] for u, v in edges]


def edges_from_json(lst):
    return canon_edges([(tuple(u), tuple(v)) for u, v in lst])


def nparts(edges):
    return len({w[0] for e in edges for w in e})


def relabel_edges(edges, sig, pis):
    """Apply setting map sig (dict or list) and outcome perms pis[x] (perm of 0..2 for source setting x)."""
    return canon_edges([((sig[u[0]], pis[u[0]][u[1]]), (sig[v[0]], pis[v[0]][v[1]])) for u, v in edges])


def all_relabelings(parts, P):
    """Yield (sig, pis) maps for the given source settings: injective setting maps into range(P),
    and all outcome permutations of each source setting."""
    for f in itertools.permutations(range(P), len(parts)):
        sig = dict(zip(parts, f))
        for perms in itertools.product(itertools.permutations(range(3)), repeat=len(parts)):
            yield sig, dict(zip(parts, perms))


def canonical_form(edges):
    """Canonical form of an edge set under relabelling of settings (any bijection between used
    settings, compressed to 0..k-1) and of outcomes within each setting.  Brute force over
    k! * 6^k maps (k <= 5: at most 933,120); used only for de-duplication / audit."""
    edges = canon_edges(edges)
    parts = sorted({w[0] for e in edges for w in e})
    k = len(parts)
    best = None
    for sig_t in itertools.permutations(range(k)):
        sig = dict(zip(parts, sig_t))
        for perms in itertools.product(itertools.permutations(range(3)), repeat=k):
            pis = dict(zip(parts, perms))
            img = tuple(relabel_edges(edges, sig, pis))
            if best is None or img < best:
                best = img
    return best


# ---------------------------------------------------------------- lazy embedding (returns maps)
class LazyCore:
    """Images of a core inside a graph under injective setting maps and outcome relabellings.
    Adapted from attack/state/cegar5x8/lazyembed.py, but also returns the vertex map of each image
    so that every lazily added blocking clause can be audited as an image of a certified core."""

    def __init__(self, edges, idx):
        self.idx = idx
        self.edges = canon_edges(edges)
        adj = {}
        for u, v in self.edges:
            adj.setdefault(u, set()).add(v)
            adj.setdefault(v, set()).add(u)
        self.adj = adj
        self.deg = {w: len(s) for w, s in adj.items()}
        verts = set(adj)
        order, placed = [], set()
        while len(order) < len(verts):
            cand = [w for w in verts if w not in placed]
            w = max(cand, key=lambda q: (len(adj[q] & placed), self.deg[q], -q[0], -q[1]))
            order.append(w)
            placed.add(w)
        self.order = order
        self.prev_nb = [[d for d in adj[c] if d in set(order[:k])] for k, c in enumerate(order)]

    def images(self, gadj, gdeg, cap=64):
        if len(self.edges) > sum(gdeg.values()) // 2:
            return []
        order, prev_nb, cdeg = self.order, self.prev_nb, self.deg
        vm, pm, used, pm_used = {}, {}, set(), set()
        out = {}
        n = len(order)

        def rec(k):
            if len(out) >= cap:
                return
            if k == n:
                img = tuple(canon_edges([(vm[u], vm[v]) for u, v in self.edges]))
                if img not in out:
                    out[img] = dict(vm)
                return
            c = order[k]
            pn = prev_nb[k]
            if pn:
                cands = set(gadj.get(vm[pn[0]], ()))
                for d in pn[1:]:
                    cands &= gadj.get(vm[d], set())
            else:
                cands = set(gdeg)
            if c[0] in pm:
                p = pm[c[0]]
                cands = [t for t in cands if t[0] == p]
                newpart = False
            else:
                cands = [t for t in cands if t[0] not in pm_used]
                newpart = True
            for t in sorted(cands):
                if t in used or gdeg.get(t, 0) < cdeg[c]:
                    continue
                vm[c] = t
                used.add(t)
                if newpart:
                    pm[c[0]] = t[0]
                    pm_used.add(t[0])
                rec(k + 1)
                del vm[c]
                used.discard(t)
                if newpart:
                    del pm[c[0]]
                    pm_used.discard(t[0])
                if len(out) >= cap:
                    return

        rec(0)
        return [(list(img), vmap_to_relabel(vm_)) for img, vm_ in out.items()]


def vmap_to_relabel(vm):
    """vertex map (core vertex -> graph vertex) -> (sig, pis) with pis completed to permutations."""
    sig, pis = {}, {}
    for c, t in vm.items():
        sig[c[0]] = t[0]
        pis.setdefault(c[0], {})[c[1]] = t[1]
    full = {}
    for x, mp in pis.items():
        free_src = [i for i in range(3) if i not in mp]
        free_dst = [i for i in range(3) if i not in mp.values()]
        mp = dict(mp)
        for i, j in zip(free_src, free_dst):
            mp[i] = j
        full[x] = [mp[i] for i in range(3)]
    return {'settings': {str(k): v for k, v in sig.items()}, 'outcomes': {str(k): v for k, v in full.items()}}


def apply_relabel(edges, rl):
    sig = {int(k): v for k, v in rl['settings'].items()}
    pis = {int(k): v for k, v in rl['outcomes'].items()}
    return canon_edges([((sig[u[0]], pis[u[0]][u[1]]), (sig[v[0]], pis[v[0]][v[1]])) for u, v in edges])


def graph_index(edges):
    gadj = {}
    for u, v in edges:
        u, v = tuple(u), tuple(v)
        gadj.setdefault(u, set()).add(v)
        gadj.setdefault(v, set()).add(u)
    gdeg = {w: len(s) for w, s in gadj.items()}
    return gadj, gdeg


class SerialPool:
    """Stand-in for multiprocessing.Pool inside a worker process (real3.test calls imap_unordered)."""

    def imap_unordered(self, f, jobs):
        for j in jobs:
            yield f(j)
