"""Discrete (PL) Morse classification of a phase sampled on a polar grid of rays.  FLOATING POINT.

The grid: rays i = 0..N-1 (sorted by angle, periodic), samples k = 0..M-1 at increasing distance from the
centre C (k = -1 is C itself, shared by all rays), and a virtual top vertex T (k = M) standing for the stable
curve, where the phase tends to +infinity.  The quadrilaterals are split by the diagonal (i,k)-(i+1,k+1)
(Freudenthal triangulation), C is joined to row 0 by a fan and T to row M-1 by a fan.  This triangulates a
2-sphere, so for any assignment of values (ties broken by vertex index) the PL critical points satisfy
        #min - #saddle (with multiplicity) + #max = 2,
and with T counted as one maximum,  #min - #saddle + #max(interior) = 1.

Link of (i,k) in cyclic order: (i+1,k), (i+1,k+1), (i,k+1), (i-1,k), (i-1,k-1), (i,k-1).

Missing values beyond the end of a ray are set to +BIG + k (they stand for the deep part, where the phase is
larger); missing values in the middle of a ray (a hole: the shot was not continued) are set to +BIG and every
critical point next to one is flagged 'hole'.  Critical points in the last two rows are flagged 'edge'.
"""
import numpy as np

BIG = 1e6


def prepare(F):
    """F[i, k] with NaN; returns filled array and a mask of hole vertices."""
    F = np.array(F, dtype=float)
    N, M = F.shape
    hole = np.zeros_like(F, dtype=bool)
    for i in range(N):
        fin = np.where(np.isfinite(F[i]))[0]
        last = fin[-1] if len(fin) else -1
        for k in range(M):
            if not np.isfinite(F[i, k]):
                if k > last:
                    F[i, k] = BIG + k
                else:
                    F[i, k] = BIG
                    hole[i, k] = True
    return F, hole


def classify(F, fc):
    """F[i, k] filled values (N rays, M samples), fc the centre value.  Returns a list of dicts
    (type 'min'/'saddle'/'max', i, k (k = -1: centre), value, multiplicity) and the Euler check."""
    N, M = F.shape
    # global index for tie-breaking: C = -1, T = N*M, (i,k) -> k*N + i  (so ties resolve outward)
    def key(i, k):
        if k < 0:
            return (fc, -1)
        if k >= M:
            return (np.inf, N*M)
        return (F[i % N, k], k*N + (i % N))
    crit = []
    # centre
    kc = key(0, -1)
    s = [key(i, 0) > kc for i in range(N)]
    ch = sum(s[j] != s[(j + 1) % N] for j in range(N))
    if all(s):
        crit.append(dict(type='min', i=-1, k=-1, val=fc, mult=1))
    elif not any(s):
        crit.append(dict(type='max', i=-1, k=-1, val=fc, mult=1))
    elif ch >= 4:
        crit.append(dict(type='saddle', i=-1, k=-1, val=fc, mult=ch//2 - 1))
    # vectorised over the grid
    Fp = np.full((N, M + 2), np.nan)
    Fp[:, 1:M + 1] = F
    idx = np.full((N, M + 2), 0)
    kk = np.arange(M)
    idx[:, 1:M + 1] = kk[None, :]*N + np.arange(N)[:, None]
    Fp[:, 0] = fc
    idx[:, 0] = -1
    Fp[:, M + 1] = np.inf
    idx[:, M + 1] = N*M
    # neighbour offsets (di, dk) in cyclic order
    offs = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]
    v = Fp[:, 1:M + 1]
    vi = idx[:, 1:M + 1]
    signs = []
    for di, dk in offs:
        nb = np.roll(Fp, -di, axis=0)[:, 1 + dk:M + 1 + dk]
        nbi = np.roll(idx, -di, axis=0)[:, 1 + dk:M + 1 + dk]
        # centre and top are single vertices: their index is fixed
        higher = (nb > v) | ((nb == v) & (nbi > vi))
        signs.append(higher)
    S = np.stack(signs, axis=-1)            # N x M x 6
    # collapse consecutive duplicates (k = 0: two centre entries, k = M-1: two top entries) -- they carry the
    # same sign, so they do not change the count of sign changes
    nch = np.zeros((N, M), dtype=int)
    for j in range(6):
        nch += (S[..., j] != S[..., (j + 1) % 6]).astype(int)
    allhi = S.all(-1)
    alllo = (~S).all(-1)
    for i, k in zip(*np.where(allhi)):
        crit.append(dict(type='min', i=int(i), k=int(k), val=float(F[i, k]), mult=1))
    for i, k in zip(*np.where(alllo)):
        crit.append(dict(type='max', i=int(i), k=int(k), val=float(F[i, k]), mult=1))
    for i, k in zip(*np.where(nch >= 4)):
        crit.append(dict(type='saddle', i=int(i), k=int(k), val=float(F[i, k]), mult=int(nch[i, k]//2 - 1)))
    nmin = sum(c['mult'] for c in crit if c['type'] == 'min')
    nmax = sum(c['mult'] for c in crit if c['type'] == 'max')
    nsad = sum(c['mult'] for c in crit if c['type'] == 'saddle')
    return crit, nmin - nsad + nmax + 1      # + 1 for T; must be 2


def flag(crit, hole, F):
    N, M = F.shape
    for c in crit:
        c['hole'] = False
        c['edge'] = c['k'] >= M - 2
        c['big'] = c['k'] >= 0 and F[c['i'], c['k']] >= BIG
        if c['k'] >= 0:
            for di in (-1, 0, 1):
                for dk in (-1, 0, 1):
                    kk = c['k'] + dk
                    if 0 <= kk < M and hole[(c['i'] + di) % N, kk]:
                        c['hole'] = True
    return crit


if __name__ == '__main__':
    # self-test on an analytic function with known critical points on the unit disk:
    # f = 1/(1-r^2) + a*bump: a min at 0 plus a min/saddle pair from a bump
    N, M = 360, 120
    ang = np.linspace(0, 2*np.pi, N, endpoint=False)
    rho = np.linspace(0.005, 0.995, M)
    A, R = np.meshgrid(ang, rho, indexing='ij')
    X, Y = R*np.cos(A), R*np.sin(A)
    f = 1/(1 - R**2) - 0.6*np.exp(-((X - 0.6)**2 + Y**2)/0.01)
    F, hole = prepare(f)
    crit, chi = classify(F, 1.0)
    print('chi =', chi)
    for c in crit:
        print(c['type'], c['i'], c['k'], round(c['val'], 4), c['mult'])
