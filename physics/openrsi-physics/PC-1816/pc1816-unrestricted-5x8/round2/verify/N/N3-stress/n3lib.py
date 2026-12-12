"""Independent tools for the N3 stress check (verifier code; shares no code with
round2/anystate except reading its JSON).  Exact Eisenstein arithmetic for rays,
special lines and hit masks; Clarabel distance SOCP  d(E) = min ||I - X||_F,
X in cone(E), for robust (tolerance-aware) cone membership at G = I."""
import itertools, os
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ[v]='1'
import numpy as np
import scipy.sparse as sp
import clarabel

# ---- exact Z[w], w = exp(2 pi i/3):  (a,b) = a + b w,  w^2 = -1 - w
def emul(x, y):
    a, b = x; c, d = y
    return (a*c - b*d, a*d + b*c - b*d)
def eadd(x, y): return (x[0]+y[0], x[1]+y[1])
def esub(x, y): return (x[0]-y[0], x[1]-y[1])
def econj(x): a, b = x; return (a - b, -b)
Z0 = (0, 0)
W6 = [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]   # exp(2 pi i k/6)
def ecomplex(x): return x[0] + x[1]*np.exp(2j*np.pi/3)
def einner(a, v):   # sum conj(a_i) v_i
    s = Z0
    for ai, vi in zip(a, v): s = eadd(s, emul(econj(ai), vi))
    return s
def ecross_conj(a, b):   # conj(a x b): orthogonal (Hermitian) to a and b
    c = [esub(emul(a[1],b[2]), emul(a[2],b[1])), esub(emul(a[2],b[0]), emul(a[0],b[2])), esub(emul(a[0],b[1]), emul(a[1],b[0]))]
    return [econj(t) for t in c]
def eparallel(u, v):
    for i, j in ((0,1),(0,2),(1,2)):
        if esub(emul(u[i],v[j]), emul(u[j],v[i])) != Z0: return False
    return True
def eiszero(v): return all(t == Z0 for t in v)

# configuration: bases D F, D = diag(1, w6^p, w6^q), from library_sweep e57 indices (checked against floats)
def config_exact(lib_idx=(10,11,12,14,16,19)):
    import sys
    ROOT='/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
    sys.path.insert(0, os.path.join(ROOT,'search'))
    import library_sweep as LS
    rays = LS.library('e57'); bases = LS.bases_of(rays)
    w6 = np.exp(2j*np.pi/6)
    alice_f, alice_e = [], []
    for b in lib_idx:
        Bf, Be = [], []
        for i in bases[b]:
            v = rays[i]
            # exact: v = phase * (w6^k_j or 0)/sqrt(nnz); keep the library vector's own phase class
            nz = [j for j in range(3) if abs(v[j]) > 1e-9]
            ex = []
            for j in range(3):
                if abs(v[j]) < 1e-9: ex.append(Z0); continue
                z = v[j]*np.sqrt(len(nz))
                k = int(round(np.angle(z)/(np.pi/3))) % 6
                assert abs(z - w6**k) < 1e-9
                ex.append(W6[k])
            Bf.append(np.array(v, dtype=complex)); Be.append(ex)
        alice_f.append(Bf); alice_e.append(Be)
    return alice_f, alice_e

class Gen:
    def __init__(self, alice_e):
        self.m = len(alice_e)
        self.rays_e = [r for B in alice_e for r in B]
        self.slot = [(x, o) for x in range(self.m) for o in range(3)]
        self.words = list(itertools.product(range(3), repeat=self.m))
        nw = len(self.words)
        fix = [[sum(1 << i for i, w in enumerate(self.words) if w[x] == o) for o in range(3)] for x in range(self.m)]
        # exact orthonormality of each basis
        for B in alice_e:
            for a, b in itertools.combinations(B, 2): assert einner(a, b) == Z0
        # distinct rays
        distinct = []
        for r in self.rays_e:
            if not any(eparallel(r, d) for d in distinct): distinct.append(r)
        self.distinct = distinct
        # special lines: conj cross products of pairs of non-parallel rays (any settings), deduped
        lines = []
        for a, b in itertools.combinations(self.rays_e, 2):
            if eparallel(a, b): continue
            c = ecross_conj(a, b)
            assert not eiszero(c)
            if not any(eparallel(c, l) for l in lines): lines.append(c)
        self.lines_e = lines
        def hit(v):
            h = 0
            for s, a in enumerate(self.rays_e):
                if einner(a, v) == Z0:
                    x, o = self.slot[s]; h |= fix[x][o]
            return h
        def contains(r):
            h = 0
            for s, a in enumerate(self.rays_e):
                if eparallel(a, r):
                    x, o = self.slot[s]; h |= fix[x][o]
            return h
        self.masks = [hit(l) for l in lines] + [contains(d) for d in distinct]
        self.nl = len(lines)
        # float data
        def fl(v):
            z = np.array([ecomplex(t) for t in v], dtype=complex); return z/np.linalg.norm(z)
        self.lines = [fl(l) for l in lines]
        self.planes = []
        for d in distinct:
            a = fl(d)
            _, _, vh = np.linalg.svd(a.conj()[None, :])
            U = np.array([vh[1].conj(), vh[2].conj()]).T
            assert np.allclose(a.conj() @ U, 0, atol=1e-12)
            self.planes.append(U)
        self.ALL = (1 << nw) - 1
        self.nw = nw

    def elig(self, w):
        e = 0
        for g, mk in enumerate(self.masks):
            if (mk >> w) & 1: e |= 1 << g
        return e
    def closure(self, E):
        clo = self.ALL
        for g in range(len(self.masks)):
            if (E >> g) & 1: clo &= self.masks[g]
        return clo

S2 = np.sqrt(2.0)
def svec(M):
    return np.array([M[0,0].real, M[1,1].real, M[2,2].real, S2*M[0,1].real, S2*M[0,1].imag,
                     S2*M[0,2].real, S2*M[0,2].imag, S2*M[1,2].real, S2*M[1,2].imag])

class Dist:
    """d(E) = min ||G - X||_F over X in cone(E) (G default I, trace 3)."""
    def __init__(self, gen, G=None, tol=1e-10):
        self.gen = gen
        self.G = np.eye(3, dtype=complex) if G is None else np.asarray(G, dtype=complex)
        self.gv = svec(self.G)
        self.Lv = [svec(np.outer(v, v.conj())) for v in gen.lines]
        self.Pv = []
        for U in gen.planes:
            u1, u2 = U[:, 0], U[:, 1]
            o11 = np.outer(u1, u1.conj()); o22 = np.outer(u2, u2.conj()); o12 = np.outer(u1, u2.conj()); o21 = np.outer(u2, u1.conj())
            self.Pv.append(np.array([svec(o11), svec(o22), svec(o12 + o21), svec(1j*(o12 - o21))]).T)  # 9x4: y1,y2,y3,y4
        self.cache = {}
        self.tol = tol
        self.nsolve = 0
        self.status_count = {}
    def d(self, E):
        if E in self.cache: return self.cache[E]
        idx = [g for g in range(len(self.gen.masks)) if (E >> g) & 1]
        Ls = [g for g in idx if g < self.gen.nl]
        Ps = [g - self.gen.nl for g in idx if g >= self.gen.nl]
        nL, nP = len(Ls), len(Ps)
        nvar = 1 + nL + 4*nP     # s, c, y
        rows, cols, vals, b = [], [], [], []
        cones = []
        r = 0
        # SOC_10: (s, gv - X) : slack = b - A x  -> row0: -s ; rows 1..9: +Xcoef, b = gv
        rows.append(0); cols.append(0); vals.append(-1.0); b.append(0.0)
        for q, g in enumerate(Ls):
            for i in range(9):
                if self.Lv[g][i] != 0: rows.append(1+i); cols.append(1+q); vals.append(self.Lv[g][i])
        for q, p in enumerate(Ps):
            M = self.Pv[p]
            for i in range(9):
                for j in range(4):
                    if M[i, j] != 0: rows.append(1+i); cols.append(1+nL+4*q+j); vals.append(M[i, j])
        b.extend(list(self.gv)); r = 10
        cones.append(clarabel.SecondOrderConeT(10))
        if nL:
            for q in range(nL):
                rows.append(r+q); cols.append(1+q); vals.append(-1.0); b.append(0.0)
            r += nL
            cones.append(clarabel.NonnegativeConeT(nL))
        for q in range(nP):
            c0 = 1 + nL + 4*q
            # (y1+y2, y1-y2, 2y3, 2y4) in SOC4 ; slack = -A x
            Mq = [[1,1,0,0],[1,-1,0,0],[0,0,2,0],[0,0,0,2]]
            for i in range(4):
                for j in range(4):
                    if Mq[i][j] != 0: rows.append(r+i); cols.append(c0+j); vals.append(-float(Mq[i][j]))
                b.append(0.0)
            r += 4
            cones.append(clarabel.SecondOrderConeT(4))
        A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
        q = np.zeros(nvar); q[0] = 1.0
        st = clarabel.DefaultSettings(); st.verbose = False; st.max_iter = 400
        st.tol_gap_abs = self.tol; st.tol_gap_rel = self.tol; st.tol_feas = self.tol
        sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), q, A, np.array(b), cones, st).solve()
        status = str(sol.status).split('.')[-1]
        self.status_count[status] = self.status_count.get(status, 0) + 1
        self.nsolve += 1
        x = np.array(sol.x)
        # recompute the residual explicitly from the returned (projected) decomposition
        c = np.maximum(x[1:1+nL], 0)
        X = np.zeros(9)
        for qq, g in enumerate(Ls): X += c[qq]*self.Lv[g]
        for qq, p in enumerate(Ps):
            y = x[1+nL+4*qq:1+nL+4*qq+4]
            # project Y onto PSD
            Y = np.array([[y[0], y[2]+1j*y[3]],[y[2]-1j*y[3], y[1]]])
            ev, V = np.linalg.eigh(Y); ev = np.maximum(ev, 0); Y = (V*ev) @ V.conj().T
            yy = np.array([Y[0,0].real, Y[1,1].real, Y[0,1].real, Y[0,1].imag])
            X += self.Pv[p] @ yy
        dval = float(np.linalg.norm(self.gv - X))
        res = (dval, status, float(sol.obj_val))
        self.cache[E] = res
        return res
