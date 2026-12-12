#!/usr/bin/env python3
"""C8 stress (run 2): consistency of the lazy-blocking path, checked on the saved outputs.

Each X5 set k was extracted from a SAT model (after minimisation) that, by construction of
exact_cegar.py, contained no relabelled image of any earlier blocked set (preloaded P4/X4,
the 55 certified P5 cores, X5 sets < k): fully blocked sets cannot occur in a model, and
lazily blocked ones are caught by embed() before the realizability test.  So no X5 set may
contain an image of an earlier set.  A containment would expose an embed()/blocking bug.
Uses an independent brute-force embedder (not nonmax/embed.py).  Also records exact
duplicates (up to relabelling) among all 131 sets.
"""
import itertools
import json
import os

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
CERT = os.path.join(ROOT, 'attack', 'exact', 'certify')


def canon(e):
    u, v = e
    return (u, v) if u < v else (v, u)


def norm(C):
    return frozenset(canon((tuple(u), tuple(v))) for u, v in C)


def contains_image(small, big):
    """Brute force over injective setting maps and outcome permutations (independent code)."""
    sp = sorted({u[0] for e in small for u in e})
    bp = sorted({u[0] for e in big for u in e})
    if len(sp) > len(bp) or len(small) > len(big):
        return False
    bigset = set(big)
    # degree pruning per setting map is cheap enough at these sizes
    perms3 = list(itertools.permutations(range(3)))
    for f in itertools.permutations(bp, len(sp)):
        fm = dict(zip(sp, f))
        # try outcome permutations setting by setting with early edge checks
        order = sp

        def rec(k, pm):
            if k == len(order):
                return True
            x = order[k]
            for p in perms3:
                pm[x] = p
                ok = True
                for (u, v) in small:
                    if u[0] in pm and v[0] in pm and (u[0] == x or v[0] == x):
                        img = canon(((fm[u[0]], pm[u[0]][u[1]]), (fm[v[0]], pm[v[0]][v[1]])))
                        if img not in bigset:
                            ok = False
                            break
                if ok and rec(k + 1, pm):
                    return True
                del pm[x]
            return False

        if rec(0, {}):
            return True
    return False


def main():
    p4 = json.load(open(os.path.join(ROOT, 'nonmax', 'results', 'cegar_P4B11_state.json')))['cores']
    p5 = json.load(open(os.path.join(ROOT, 'nonmax', 'results', 'cegar_B8_state.json')))['cores']
    x4 = json.load(open(os.path.join(CERT, 'exact_cegar_X4_state.json')))['cores']
    x5 = json.load(open(os.path.join(CERT, 'exact_cegar_X5_state.json')))['cores']
    have = lambda tag, k: os.path.exists(os.path.join(CERT, 'certificates', f'{tag}_core{k:03d}.json'))
    pre = [(f'P4[{k}]', norm(C)) for k, C in enumerate(p4) if have('P4', k)]
    pre += [(f'X4[{k}]', norm(C)) for k, C in enumerate(x4)]
    pre += [(f'P5[{k}]', norm(C)) for k, C in enumerate(p5) if have('P5', k)]
    X = [(f'X5[{k}]', norm(C)) for k, C in enumerate(x5)]
    viol = []
    for k, (name, S) in enumerate(X):
        earlier = pre + X[:k]
        for ename, E in earlier:
            if contains_image(sorted(E), sorted(S)):
                viol.append([name, ename])
    # later X5 sets containing earlier ones is the violation; also report the reverse (harmless)
    rev = []
    for k, (name, S) in enumerate(X):
        for j in range(k + 1, len(X)):
            if contains_image(sorted(X[j][1]), sorted(S)):
                rev.append([name, X[j][0]])
    out = {'n_preloaded': len(pre), 'n_x5': len(X), 'violations_x5_contains_earlier': viol,
           'x5_contains_later_x5 (harmless)': rev}
    with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'novelty_check.json'), 'w') as f:
        json.dump(out, f, indent=1)
    print(json.dumps(out))


if __name__ == '__main__':
    main()
