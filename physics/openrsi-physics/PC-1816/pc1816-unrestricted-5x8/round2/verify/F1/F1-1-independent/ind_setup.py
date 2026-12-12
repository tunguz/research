#!/usr/bin/env python3
"""Independent rebuild (verifier F1-1) of the seven-basis Fourier configuration:
standard basis + diag(1,1,zeta^b) F, b = 0..5, zeta = exp(i pi/3), omega = exp(2 pi i/3).
Basis b vectors: u_j = (1, omega^j, zeta^b omega^(2j))/sqrt3, j = 0,1,2.
Alice rays a = u (the stored steered rays; conj(u) gives the conjugate, equivalent problem).  Words: index tuples (std, b0..b5) in itertools.product order.
Generators: special lines = distinct common perpendiculars of ALL pairs of
non-parallel rays (same-basis pairs give the Alice rays themselves), and the
21 planes PSD(a^perp).  Written from scratch; shares no code with the track.
"""
import itertools
import numpy as np

TOL = 1e-9
om = np.exp(2j * np.pi / 3)
ze = np.exp(1j * np.pi / 3)


def build_rays():
    U = [[np.eye(3, dtype=complex)[k] for k in range(3)]]
    for b in range(6):
        U.append([np.array([1, om ** j, ze ** b * om ** (2 * j)]) / np.sqrt(3) for j in range(3)])
    # The archived configuration file stores these vectors as the steered rays
    # (evaluator.Config takes 'a list of steered rays'), so use them as rays directly.
    # (Using conj(u) instead gives the complex-conjugate problem, equivalent for the claim.)
    A = [[u.copy() for u in B] for B in U]
    return U, A


def perp(a, b):
    v = np.conj(np.cross(a, b))                       # v^dagger a = 0 = v^dagger b
    n = np.linalg.norm(v)
    return None if n < 1e-9 else v / n


def same_line(u, v):
    return abs(abs(np.vdot(u, v)) - 1) < 1e-8


class Config:
    def __init__(self):
        self.U, self.A = build_rays()
        self.m = 7
        self.rays = [(x, o, self.A[x][o]) for x in range(7) for o in range(3)]
        self.words = list(itertools.product(range(3), repeat=7))
        self.widx = {w: i for i, w in enumerate(self.words)}
        self.NW = len(self.words)
        # lines
        lines = []
        for (x1, o1, a), (x2, o2, b) in itertools.combinations(self.rays, 2):
            if same_line(a, b):
                continue
            v = perp(a, b)
            if v is None:
                continue
            if not any(same_line(v, w) for w in lines):
                lines.append(v)
        self.lines = lines
        self.nl = len(lines)
        self.ng = self.nl + 21
        # incidences: R[g] = set of (x,o) rays orthogonal to line g (for lines), or the ray itself (planes)
        self.orth = np.zeros((self.nl, 7, 3), dtype=bool)
        for g, v in enumerate(lines):
            for (x, o, a) in self.rays:
                if abs(np.vdot(v, a)) < 1e-9:
                    self.orth[g, x, o] = True
        W = np.array(self.words)                      # NW x 7
        hit = np.zeros((self.ng, self.NW), dtype=bool)
        for g in range(self.nl):
            for x in range(7):
                hit[g] |= self.orth[g, x][W[:, x]]
        for p, (x, o, a) in enumerate(self.rays):
            hit[self.nl + p] = (W[:, x] == o)
        self.hit = hit
        # plane bases (3x2 orthonormal basis of a^perp)
        self.plane_basis = []
        for (x, o, a) in self.rays:
            _, _, vh = np.linalg.svd(a.conj()[None, :])
            B = np.array([vh[1].conj(), vh[2].conj()]).T
            assert np.allclose(a.conj() @ B, 0, atol=1e-12)
            self.plane_basis.append(B)

    # ---------------------------------------------------------------- symmetry
    def symmetry_group(self, nroot=36):
        """All maps r -> U r or U conj(r), U = P diag(1,z2,z3), z in nroot-th roots,
        permuting the 21 rays and mapping bases onto bases."""
        Ar = np.array([a for (_, _, a) in self.rays])          # 21 x 3
        zs = np.exp(2j * np.pi * np.arange(nroot) / nroot)
        out, seen = [], set()
        for P in itertools.permutations(range(3)):
            Pm = np.eye(3)[list(P)]
            for i2 in range(nroot):
                for i3 in range(nroot):
                    Um = Pm @ np.diag([1, zs[i2], zs[i3]])
                    for cj in (False, True):
                        img = (np.conj(Ar) if cj else Ar) @ Um.T      # rows U r
                        ov = np.abs(img.conj() @ Ar.T)                # |<img_s, r_t>|
                        hitm = np.abs(ov - 1) < 1e-8
                        if not np.all(hitm.sum(1) == 1):
                            continue
                        rp = hitm.argmax(1)
                        # bases to bases
                        bmap = {}
                        ok = True
                        for s in range(21):
                            x, o, _ = self.rays[s]
                            x2, o2, _ = self.rays[rp[s]]
                            if bmap.setdefault(x, x2) != x2:
                                ok = False
                                break
                        if not ok or len(set(bmap.values())) != 7:
                            continue
                        key = tuple(rp.tolist())
                        if key in seen:
                            continue
                        seen.add(key)
                        out.append({'U': Um, 'conj': cj, 'ray_perm': rp})
        # word and generator permutations
        for s in out:
            rp = s['ray_perm']
            wp = np.empty(self.NW, dtype=np.int64)
            for i, w in enumerate(self.words):
                w2 = [None] * 7
                for x, o in enumerate(w):
                    x2, o2, _ = self.rays[rp[3 * x + o]]
                    w2[x2] = o2
                wp[i] = self.widx[tuple(w2)]
            s['word_perm'] = wp
            gp = []
            Um, cj = s['U'], s['conj']
            for g in range(self.nl):
                v2 = Um @ (np.conj(self.lines[g]) if cj else self.lines[g])
                t = [h for h in range(self.nl) if same_line(self.lines[h], v2)]
                assert len(t) == 1
                gp.append(t[0])
            for p in range(21):
                gp.append(self.nl + int(rp[p]))
            s['gen_perm'] = np.array(gp)
        return out


REPS = [((0, 0, 0, 0, 0, 1, 1), 93), ((0, 0, 0, 0, 1, 1, 1), 124),
        ((0, 0, 0, 0, 1, 1, 2), 29), ((0, 0, 0, 1, 0, 1, 1), 38)]     # weights in units of 1/2088
DEN = 2088
