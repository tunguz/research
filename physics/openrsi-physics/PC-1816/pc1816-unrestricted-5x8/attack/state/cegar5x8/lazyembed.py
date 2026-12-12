#!/usr/bin/env python3
"""Fast enumeration of the images of a core inside a proposal graph.

Same semantics as cegar5x8.embed_all / nonmax/embed.py: settings are mapped injectively,
outcomes within a setting are relabelled (vertex map injective), and every core edge must
map to a graph edge.  Speed-ups: core structure precomputed once; vertices are placed in a
connected order (each next vertex has the most already-placed neighbours) so adjacency
prunes early; candidates are restricted to graph neighbours of a placed core neighbour and
to graph vertices of sufficient degree.
"""


def canon(u, v):
    return (u, v) if u < v else (v, u)


class LazyCore:
    def __init__(self, edges):
        self.edges = [(tuple(u), tuple(v)) for u, v in edges]
        adj = {}
        for u, v in self.edges:
            adj.setdefault(u, set()).add(v)
            adj.setdefault(v, set()).add(u)
        self.adj = adj
        self.deg = {w: len(s) for w, s in adj.items()}
        verts = set(adj)
        order = []
        placed = set()
        while len(order) < len(verts):
            cand = [w for w in verts if w not in placed]
            # most placed neighbours first, then highest degree, then label (deterministic)
            w = max(cand, key=lambda q: (len(adj[q] & placed), self.deg[q], [-q[0], -q[1]]))
            order.append(w)
            placed.add(w)
        self.order = order
        self.prev_nb = [[d for d in adj[c] if d in set(order[:k])] for k, c in enumerate(order)]
        self.nedges = len(self.edges)

    def images(self, gadj, gdeg, gparts, cap=24):
        if self.nedges > sum(gdeg.values()) // 2:
            return []
        order, prev_nb, cdeg = self.order, self.prev_nb, self.deg
        vm, pm, used = {}, {}, set()
        pm_used = set()
        out = set()
        n = len(order)

        def rec(k):
            if len(out) >= cap:
                return
            if k == n:
                out.add(tuple(sorted(canon(vm[u], vm[v]) for u, v in self.edges)))
                return
            c = order[k]
            pn = prev_nb[k]
            if pn:
                # candidates: common graph neighbours of the images of placed core neighbours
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
        return [list(img) for img in out]


def graph_index(edges):
    gadj = {}
    for u, v in edges:
        u, v = tuple(u), tuple(v)
        gadj.setdefault(u, set()).add(v)
        gadj.setdefault(v, set()).add(u)
    gdeg = {w: len(s) for w, s in gadj.items()}
    return gadj, gdeg, sorted({w[0] for w in gadj})
