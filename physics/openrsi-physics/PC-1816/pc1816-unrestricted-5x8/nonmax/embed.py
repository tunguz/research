#!/usr/bin/env python3
"""Find an image of a core (edge set on labelled settings/outcomes) inside a
graph, under relabelling of settings (injective) and of outcomes within each
setting.  Returns the image edge list or None."""


def embed(core, graph):
    gadj = {}
    for u, v in graph:
        gadj.setdefault(u, set()).add(v)
        gadj.setdefault(v, set()).add(u)
    cverts = sorted({w for e in core for w in e}, key=lambda w: -sum(1 for e in core if w in e))
    cadj = {}
    for u, v in core:
        cadj.setdefault(u, set()).add(v)
        cadj.setdefault(v, set()).add(u)
    gparts = sorted({w[0] for w in gadj})
    vm, pm, used = {}, {}, set()

    def rec(k):
        if k == len(cverts):
            return True
        c = cverts[k]
        if c[0] in pm:
            parts = [pm[c[0]]]
        else:
            parts = [p for p in gparts if p not in pm.values()]
        for p in parts:
            newpart = c[0] not in pm
            for i in range(3):
                t = (p, i)
                if t in used:
                    continue
                ok = all((vm[d] in gadj.get(t, ())) for d in cadj[c] if d in vm)
                if not ok:
                    continue
                vm[c] = t
                used.add(t)
                if newpart:
                    pm[c[0]] = p
                if rec(k + 1):
                    return True
                del vm[c]
                used.discard(t)
                if newpart:
                    del pm[c[0]]
        return False

    if rec(0):
        return [(vm[u], vm[v]) for u, v in core]
    return None
