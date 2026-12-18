"""Component count of the integer levels of It on the base (ray, sample) grid. Floating point.

The base samples (before adaptive refinement) sit at the same rho/rho_s on every ray, so they form a
topological grid (theta_i, k) of the sampled region (an annulus around c(K) for a full circle, periodic in
theta; a rectangle for a sector). For every integer L = n + 1 the superlevel set {It > L} and the sublevel set
{It < L} are labelled (4-connectivity for one, 8 for the other, both ways round). Expected: one component of
each, i.e. the order-n set is a single closed curve (full circle) or a single arc through the sector. Every
additional component is an island, i.e. a closed order-n curve separate from the main one at the grid
resolution; it is reported with its size, position, It range and whether d0 changes sign on it (affine marks).

Samples closer to the stable curve than 10^-UCUT rho_s are treated as missing and assigned to the superlevel
side (the precision floor is at the stable curve). Isolated failed shots (overshoot of G past 5/4 after the
return witness; never solutions) are filled with the mean of their neighbours. For a full circle the centre
c(K) is added as an innermost row, so the grid is a disk and a level curve that does not enclose c(K) is an
island. Positive control: at K = 0.03849 (between K_1 and M_1) the order-1 set is the known small circle
without affine marks, attached to Kerr only through K = K_1; it is found as an island.

Run:  python cx_components.py SCRATCH [subdir] [out.txt]
"""
import glob
import pathlib
import sys

import numpy as np
from scipy import ndimage

UCUT = 11.0


def resonance(n):
    l = n + 3
    b = 10.0/(3*l*(l + 1) - 8)
    m = (1 - b)/3
    return 8*m**3*(1 - m)**2*(1 - 2*m)
S4 = ndimage.generate_binary_structure(2, 1)
S8 = ndimage.generate_binary_structure(2, 2)


def label_periodic(B, struct, periodic):
    lab, n = ndimage.label(B, structure=struct)
    if periodic and n > 1:
        # merge labels across the seam theta = 0 / 2 pi (first and last rows)
        parent = list(range(n + 1))

        def find(a):
            while parent[a] != a:
                parent[a] = parent[parent[a]]
                a = parent[a]
            return a
        last, first = lab[-1], lab[0]
        ncol = B.shape[1]
        for j in range(ncol):
            for dj in ((0,) if struct is S4 else (-1, 0, 1)):
                jj = j + dj
                if 0 <= jj < ncol and last[j] and first[jj]:
                    a, b = find(last[j]), find(first[jj])
                    if a != b:
                        parent[a] = b
        roots = np.array([find(a) for a in range(n + 1)])
        lab = roots[lab]
        lab[~B] = 0
        u = np.unique(lab[lab > 0])
        remap = np.zeros(n + 1, dtype=int)
        remap[u] = np.arange(1, len(u) + 1)
        lab = remap[lab]
        n = len(u)
    return lab, n


def analyze(path):
    z = np.load(path)
    K = float(z['K'])
    out, dist, rho_s, th, ok = z['out'], z['dist'], z['rho_s'], z['theta'], z['ok']
    base = z['base']
    nr = len(th)
    nb = int(base[np.argmax(ok)].sum())
    It = np.full((nr, nb), np.nan)
    d0 = np.full((nr, nb), np.nan)
    fr = np.full((nr, nb), np.nan)
    for i in range(nr):
        if ok[i]:
            sel = np.where(base[i])[0][:nb]
            v = np.where(out[i, sel, 1] == 2, out[i, sel, 3], np.nan)
            v = np.where(dist[i, sel] >= 10.0**(-UCUT)*rho_s[i], v, np.nan)
            It[i] = v
            d0[i] = out[i, sel, 4]
            fr[i] = 1 - dist[i, sel]/rho_s[i]
    periodic = (th.max() - th.min()) > 6.2
    # failed shots inside the grid (not the precision-floor rim): fill with the mean of the available
    # 8-neighbours (they are isolated cells in low-It regions where the shot overshoots G = 1)
    deep = np.zeros_like(It, dtype=bool)
    for i in range(nr):
        if ok[i]:
            sel = np.where(base[i])[0][:nb]
            deep[i] = dist[i, sel] < 10.0**(-UCUT)*rho_s[i]
    nfill = 0
    for _ in range(3):
        holes = np.argwhere(np.isnan(It) & ~deep)
        for i, k in holes:
            nb_ = [It[(i + a) % nr if periodic else i + a, k + b] for a in (-1, 0, 1) for b in (-1, 0, 1)
                   if (a or b) and 0 <= k + b < nb and (periodic or 0 <= i + a < nr)]
            nb_ = [x for x in nb_ if not np.isnan(x)]
            if nb_:
                It[i, k] = float(np.mean(nb_))
                nfill += 1
    missing = np.isnan(It)
    if periodic:
        # close the annulus into a disk: add the centre c(K) as an innermost row (one shot just off c(K),
        # where d0 = 0 makes the mode vanish identically), so that a level curve that does not enclose c(K)
        # becomes an island
        import cx_lib as C
        cK = z['c']
        oc = C.shot(cK[0] + 1e-7, cK[1], K, want=2)
        vc = oc[3] if oc[1] == 2 else np.nan
        It = np.concatenate([np.full((nr, 1), vc), It], axis=1)
        d0 = np.concatenate([np.full((nr, 1), 0.0), d0], axis=1)
        fr = np.concatenate([np.zeros((nr, 1)), fr], axis=1)
        missing = np.isnan(It)
        nb += 1
    Itf = np.where(missing, np.inf, It)
    res = []
    top = int(np.floor(np.nanmax(It)))
    for L in range(1, top + 1):
        if L <= np.nanmin(It):
            continue
        hi = Itf > L
        lo = ~hi
        rows = []
        for name, B, st in (('above', hi, S4), ('below', lo, S8), ('above8', hi, S8), ('below4', lo, S4)):
            lab, n = label_periodic(B, st, periodic)
            rows.append((name, lab, n))
        nab, nbe = rows[0][2], rows[1][2]
        islands = []
        for name, lab, n in rows[:2]:
            if n <= 1:
                continue
            sizes = ndimage.sum(np.ones_like(lab), lab, index=np.arange(1, n + 1))
            main = int(np.argmax(sizes)) + 1
            for c in range(1, n + 1):
                if c == main:
                    continue
                m = lab == c
                ii, kk = np.where(m)
                # closure: the component plus its 4-neighbours
                mm = ndimage.binary_dilation(m, structure=S4)
                dd = d0[mm]
                marks = bool(np.nanmin(dd) < 0 < np.nanmax(dd))
                islands.append(dict(side=name, size=int(m.sum()), theta=float(np.mean(th[ii])),
                                    frac=float(np.nanmean(fr[ii, kk])), It=(float(np.nanmin(It[m])), float(np.nanmax(It[m]))),
                                    touches_edge=bool((kk.min() == 0 and not periodic) or kk.max() == nb - 1 or
                                                      (not periodic and (ii.min() == 0 or ii.max() == nr - 1))),
                                    affine=marks))
        # affine marks on the level set: d0 takes both signs on the cells next to the level curve
        edge_cells = lo & (ndimage.binary_dilation(hi, structure=S4) if not periodic else
                           np.roll(hi, 1, 0) | np.roll(hi, -1, 0) | np.pad(hi[:, 1:], ((0, 0), (0, 1))) |
                           np.pad(hi[:, :-1], ((0, 0), (1, 0))))
        if periodic:
            edge_cells[:, 0] = False                   # the centre row carries no d0
        dd = d0[edge_cells]
        marks = bool(dd.size and np.nanmin(dd) < 0 < np.nanmax(dd))
        n = L - 1
        expected = K < resonance(n)
        res.append(dict(L=L, above=nab, below=nbe, above8=rows[2][2], below4=rows[3][2], islands=islands,
                        marks=marks, marks_expected=expected))
    return K, nr, nb, periodic, (int(missing.sum()), nfill), res


def fmt(K, nr, nb, periodic, nmiss, res):
    lines = ['K=%.8g grid %d x %d (%s), samples beyond the precision floor %d, failed shots filled from neighbours %d'
             % (K, nr, nb, 'full circle' if periodic else 'sector', nmiss[0], nmiss[1])]
    extra = [r for r in res if r['islands'] or r['above'] != 1 or r['below'] != 1]
    isl = [(r['L'], q) for r in res for q in r['islands'] if not q['touches_edge']]
    lines.append('  levels L = n+1 checked: %d..%d; levels with more than one component above or below: %d; '
                 'ISLANDS (extra components not touching the grid edge): %d'
                 % (res[0]['L'] if res else -1, res[-1]['L'] if res else -1, len(extra), len(isl)))
    if periodic:
        mm = [r['L'] - 1 for r in res if r['marks'] != r['marks_expected']]
        nomarks = [r['L'] - 1 for r in res if not r['marks']]
        lines.append('  orders whose single curve has no affine marks: %s; mismatches with "marks iff K < K_n": %s'
                     % (nomarks if nomarks else 'none', mm if mm else 'none'))
    if extra and not isl:
        lines.append('    (all extra components touch the edge of the grid: in a sector, the tongue of low It at the '
                     'double end reaches the deep edge of the sector and splits the superlevel set in two)')
    for r in (extra[:3] if not isl else extra[:12]):
        lines.append('    L=%d: above %d (8-conn %d), below %d (4-conn %d); islands: %s'
                     % (r['L'], r['above'], r['above8'], r['below'], r['below4'],
                        ['%s size %d theta %.4f frac %.6f It [%.3f, %.3f] edge %s affine %s'
                         % (q['side'], q['size'], q['theta'], q['frac'], q['It'][0], q['It'][1], q['touches_edge'],
                            q['affine']) for q in r['islands'][:4]]))
    return '\n'.join(lines)


def main():
    scratch = pathlib.Path(sys.argv[1])
    sub = sys.argv[2] if len(sys.argv) > 2 else 'census'
    files = sorted(glob.glob(str(scratch/sub/'K*.npz')), key=lambda f: float(pathlib.Path(f).stem[1:]))
    text = []
    for f in files:
        t = fmt(*analyze(f))
        print(t, flush=True)
        text.append(t)
    if len(sys.argv) > 3:
        pathlib.Path(sys.argv[3]).write_text('\n'.join(text) + '\n')


if __name__ == '__main__':
    main()
