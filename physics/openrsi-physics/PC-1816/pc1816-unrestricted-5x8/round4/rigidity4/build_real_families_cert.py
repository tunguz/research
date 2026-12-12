#!/usr/bin/env python3
"""Build exact pure-rational quaternion branch-and-bound certificates proving W = empty
(over ALL shared two-qutrit states, pure or mixed, and ALL finite complex opposing POVMs)
for THREE continuous 3-dimensional real 4-basis families over ALL O in O(3):

  (R1) {I, O, D_1 O, D_2 O}      (covers all 4 subsets containing I of every Cabello-type
                                  real 5-basis sign-copy family {I, O, D_1 O, D_2 O, D_3 O})
  (R2) {O, D_1 O, D_2 O, D_3 O}  (the unique 4-basis subset omitting I)
  (R3) {I, O, O^2, O^3}          (all cyclic real 4-basis quadruples, including 4-of-5
                                  inscribed dodecahedron cubes)

where D_1 = diag(-1, 1, 1), D_2 = diag(1, -1, 1), D_3 = diag(1, 1, -1).

Uses exact Euler-Rodrigues quaternion parametrization (NO trig, NO pi, NO sqrt(3)!),
exact real symmetric integer dual matrices H_w (6 ints per word!), and the exact 1-line
Lipschitz bound:
  ||O(q) - O(q_0)||_op <= 2 * ||q - q_0||_2 / sqrt(||q||_2 * ||q_0||_2)
  ||O^T H O - O_0^T H O_0||_op <= 2 * ||H - (Tr(H)/3) I||_F * ||O - O_0||_op.

Outputs: round4/rigidity4/cert_real_families.json.gz
"""
import gzip, itertools, json, math, multiprocessing as mp, os, sys, time
import numpy as np
import scipy.sparse as sp
import clarabel

D1 = np.diag([-1., 1., 1.])
D2 = np.diag([1., -1., 1.])
D3 = np.diag([1., 1., -1.])
I3 = np.eye(3)
WORDS = list(itertools.product(range(3), repeat=4))

def quat_to_O(w, x, y, z):
    n2 = w*w + x*x + y*y + z*z
    return np.array([
        [w*w+x*x-y*y-z*z, 2*(x*y - w*z),   2*(x*z + w*y)],
        [2*(x*y + w*z),   w*w-x*x+y*y-z*z, 2*(y*z - w*x)],
        [2*(x*z - w*y),   2*(y*z + w*x),   w*w-x*x-y*y+z*z],
    ], dtype=float) / n2

def verify_symmetry_reductions():
    """Sanity-check that our charts cover 100% of O(3) modulo exact equivalences!"""
    rng = np.random.default_rng(0)
    def ray_set(B):
        cols = []
        for j in range(3):
            v = B[:, j] / np.linalg.norm(B[:, j])
            # canonical sign
            k = next(i for i in range(3) if abs(v[i]) > 1e-8)
            if v[k] < 0: v = -v
            cols.append(tuple(round(float(t), 7) for t in v))
        return tuple(sorted(cols))
    def sig(Bs):
        return tuple(sorted(
            tuple(sorted(round(float(v), 7) for v in (Bs[i].T @ Bs[j]).ravel()**2))
            for i in range(4) for j in range(i+1, 4)
        ))
    # Verify q*i, q*j, q*k preserve ray_set(O(q)) and ray_set(D_m O(q))!
    for _ in range(50):
        q = rng.normal(size=4)
        O = quat_to_O(*q)
        w, x, y, z = q
        for q2 in [(-x, w, z, -y), (-y, -z, w, x), (-z, y, -x, w)]:
            O2 = quat_to_O(*q2)
            assert ray_set(O) == ray_set(O2)
            for Dm in (D1, D2, D3):
                assert ray_set(Dm @ O) == ray_set(Dm @ O2)
        # Verify (w, x, -y, -z), (w, -x, y, -z), (w, -x, -y, z) preserve sig(R1) and sig(R2)!
        s1 = sig([I3, O, D1@O, D2@O]); s2 = sig([O, D1@O, D2@O, D3@O])
        for q2 in [(w, x, -y, -z), (w, -x, y, -z), (w, -x, -y, z), (w, y, x, -z)]:
            O2 = quat_to_O(*q2)
            assert sig([I3, O2, D1@O2, D2@O2]) == s1
            assert sig([O2, D1@O2, D2@O2, D3@O2]) == s2
        # Verify R2 also allows (w, z, y, -x) and (w, x, z, -y) -> sort 0 <= x <= y <= z!
        for q2 in [(w, z, y, -x), (w, x, z, -y)]:
            O2 = quat_to_O(*q2)
            assert sig([O2, D1@O2, D2@O2, D3@O2]) == s2
        # Verify R3 allows ALL 48 signed perms of (x, y, z)!
        s3 = sig([I3, O, O@O, O@O@O])
        for p in itertools.permutations((x, y, z)):
            for sg in itertools.product((-1, 1), repeat=3):
                O2 = quat_to_O(abs(w), sg[0]*p[0], sg[1]*p[1], sg[2]*p[2])
                assert sig([I3, O2, O2@O2, O2@O2@O2]) == s3
    # Verify Lipschitz inequality on 2000 random pairs
    for _ in range(2000):
        q0 = rng.uniform(0.0, 1.0, 4); q0[0] = 1.0
        q1 = q0 + rng.uniform(-0.15, 0.15, 4)
        O0, O1 = quat_to_O(*q0), quat_to_O(*q1)
        lhs = np.linalg.svd(O1 - O0, compute_uv=False)[0]
        rhs = 2.0 * np.linalg.norm(q1 - q0) / math.sqrt(np.linalg.norm(q0) * np.linalg.norm(q1))
        assert lhs <= rhs + 1e-12
    print("All O(3) symmetry reductions & quaternion Lipschitz inequalities verified!", flush=True)

# Real 3x3 symmetric matrix parameterization: h = (h00, h11, h22, h01, h02, h12)
def smat(h):
    return np.array([[h[0], h[3], h[4]], [h[3], h[1], h[5]], [h[4], h[5], h[2]]], dtype=float)

# Traceless Frobenius norm: ||H - (tr H / 3) I||_F = ||T6 h||_2!
# tr = h0+h1+h2; d0=h0-tr/3, d1=h1-tr/3, d2=h2-tr/3; sum d_i^2 = (2/3)(h0^2+h1^2+h2^2-h0h1-h0h2-h1h2)
# Use ONB for diagonal traceless: (h0-h1)/sqrt(2), (h0+h1-2*h2)/sqrt(6)!
T6 = np.array([
    [1/math.sqrt(2), -1/math.sqrt(2), 0., 0., 0., 0.],
    [1/math.sqrt(6),  1/math.sqrt(6), -2/math.sqrt(6), 0., 0., 0.],
    [0., 0., 0., math.sqrt(2), 0., 0.],
    [0., 0., 0., 0., math.sqrt(2), 0.],
    [0., 0., 0., 0., 0., math.sqrt(2)],
]) # 5 x 6: ||T6 h||_2 == ||H_0||_F!

# svec of 3x3 real symmetric matrix for PSDTriangleConeT(3) (6 entries!)
SV3 = np.array([
    [1., 0., 0., 0., 0., 0.],
    [0., 0., 0., math.sqrt(2), 0., 0.],
    [0., 1., 0., 0., 0., 0.],
    [0., 0., 0., 0., math.sqrt(2), 0.],
    [0., 0., 0., 0., 0., math.sqrt(2)],
    [0., 0., 1., 0., 0., 0.],
])
SV3_II, SV3_JJ = np.nonzero(SV3)
SV3_VV = SV3[SV3_II, SV3_JJ]
ID_SV3 = np.array([1., 0., 1., 0., 0., 1.])

def plane_basis_r(v):
    v = v / np.linalg.norm(v)
    piv = int(np.argmax(np.abs(v)))
    cols = []
    for i in range(3):
        if i == piv: continue
        w = np.zeros(3); w[i] = v[piv]; w[piv] = -v[i]; cols.append(w)
    u0 = cols[0]/np.linalg.norm(cols[0])
    u1 = cols[1] - np.dot(u0, cols[1])*u0; u1 /= np.linalg.norm(u1)
    return np.column_stack([u0, u1])

def lin_op_r(v):
    """Map h (6-vec) -> [p+q, p-q, 2*r] in SOC(3) for U^T H U >= 0!"""
    U = plane_basis_r(v)
    L = np.zeros((3, 6))
    for k in range(6):
        e = np.zeros(6); e[k] = 1.; Hk = smat(e)
        p = float(U[:,0] @ Hk @ U[:,0]); q = float(U[:,1] @ Hk @ U[:,1]); r = float(U[:,0] @ Hk @ U[:,1])
        L[:, k] = [p + q, p - q, 2*r]
    return L

def family_bases(fam, q):
    O = quat_to_O(*q)
    if fam == "R1":
        return [I3, O, D1 @ O, D2 @ O], [0.0, 1.0, 1.0, 1.0]
    elif fam == "R2":
        return [O, D1 @ O, D2 @ O, D3 @ O], [1.0, 1.0, 1.0, 1.0]
    elif fam == "R3":
        O2 = O @ O
        return [I3, O, O2, O2 @ O], [0.0, 1.0, 2.0, 3.0]
    raise ValueError(fam)

def box_q(chart, lo, hi):
    """chart='w1': q=(1, x, y, z); chart='z1': q=(w, x, y, 1)."""
    mid = 0.5 * (lo + hi); hw = 0.5 * (hi - lo)
    if chart == "w1":
        q0 = np.array([1.0, mid[0], mid[1], mid[2]])
        qmin = np.array([1.0, lo[0], lo[1], lo[2]])
    else:
        q0 = np.array([mid[0], mid[1], mid[2], 1.0])
        qmin = np.array([lo[0], lo[1], lo[2], 1.0])
    # Exact Lipschitz eps_O = 2 * ||hw||_2 / sqrt(||qmin||_2 * ||q0||_2) (since lo >= 0!)
    eps_O = 2.0 * float(np.linalg.norm(hw)) / math.sqrt(float(np.linalg.norm(qmin)) * float(np.linalg.norm(q0)))
    return q0, eps_O

def try_prune_real(fam, chart, lo, hi):
    q0, eps_O = box_q(chart, lo, hi)
    Bs, mults = family_bases(fam, q0)
    # Wait: plane x perturbation bound is 2 * mults[x] * eps_O * ||H_0||_F!
    # Solve SOCP over 81 real symmetric duals H_w (6 vars) + t_w (1 var: ||H_{w,0}||_F <= t_w)!
    # Tiny: only 1 + 7*81 = 568 vars, 3x3 PSD cone, SOC(3) plane cones -> ~3 ms each!!
    L = [[lin_op_r(Bs[x][:, a]) for a in range(3)] for x in range(4)]
    nw = 81; stride = 7; nvar = 1 + stride * nw
    ri, cj, vv, bl, cones = [], [], [], [], []
    r = 0
    # sum t_w <= 1
    for wi in range(nw):
        ri.append(r); cj.append(1 + stride*wi + 6); vv.append(1.0)
    bl.append(1.0); cones.append(clarabel.NonnegativeConeT(1)); r += 1
    # -(sum H_w) - lam I >= 0 (PSD(3), 6 rows)
    for p in (0, 2, 5):
        ri.append(r + p); cj.append(0); vv.append(1.0)
    for wi in range(nw):
        c0 = 1 + stride*wi
        ri.extend((r + SV3_II).tolist()); cj.extend((c0 + SV3_JJ).tolist()); vv.extend(SV3_VV.tolist())
    bl.extend([0.0]*6); cones.append(clarabel.PSDTriangleConeT(3)); r += 6
    # SOC(6): ||T6 h_w||_2 <= t_w
    t_ii, t_jj = np.nonzero(T6); t_vv = -T6[t_ii, t_jj]
    for wi in range(nw):
        c0 = 1 + stride*wi
        ri.append(r); cj.append(c0 + 6); vv.append(-1.0)
        ri.extend((r + 1 + t_ii).tolist()); cj.extend((c0 + t_jj).tolist()); vv.extend(t_vv.tolist())
        r += 6
    bl.extend([0.0]*(6*nw)); cones.extend([clarabel.SecondOrderConeT(6)]*nw)
    # 4 planes SOC(3): p + q - 2 * (2 * mult * eps_O * 1.002) * t_w >= sqrt((p-q)^2 + 4 r^2)
    shifts = [2.0 * m * eps_O * 1.002 for m in mults]
    for wi, w in enumerate(WORDS):
        c0 = 1 + stride*wi; ct = c0 + 6
        for x in range(4):
            Lx = L[x][w[x]]
            li, lj = np.nonzero(Lx)
            ri.extend((r + li).tolist()); cj.extend((c0 + lj).tolist()); vv.extend((-Lx[li, lj]).tolist())
            if shifts[x] > 0:
                ri.append(r); cj.append(ct); vv.append(2.0 * shifts[x])
            r += 3
    bl.extend([0.0]*(12*nw)); cones.extend([clarabel.SecondOrderConeT(3)]*(4*nw))
    q = np.zeros(nvar); q[0] = -1.0
    st = clarabel.DefaultSettings(); st.verbose = False
    st.tol_gap_abs = 1e-6; st.tol_gap_rel = 1e-6; st.tol_feas = 1e-6; st.max_iter = 80
    sol = clarabel.DefaultSolver(
        sp.csc_matrix((nvar, nvar)), q,
        sp.csc_matrix((vv, (ri, cj)), shape=(r, nvar)),
        np.array(bl), cones, st
    ).solve()
    if sol.x is None or float(sol.x[0]) < 5e-4:
        return None
    xsol = np.array(sol.x)
    active = []
    for wi in range(nw):
        hv = xsol[1 + stride*wi : 1 + stride*wi + 6]
        if np.linalg.norm(hv) > 1e-5:
            active.append((wi, hv))
    PBs = [[plane_basis_r(Bs[x][:, a]) for a in range(3)] for x in range(4)]
    for scale in (100, 300, 1000, 4000, 15000):
        items = []
        tot = np.zeros((3, 3))
        for wi, hv in active:
            ir = [int(round(float(v) * scale)) for v in hv]
            if not any(ir): continue
            H = smat(ir)
            h0_fn = float(np.linalg.norm(H - (np.trace(H)/3.0)*I3, 'fro'))
            w = WORDS[wi]
            deficit = 0.0
            for x in range(4):
                U = PBs[x][w[x]]
                me = float(np.min(np.linalg.eigvalsh(U.T @ H @ U)))
                req = 2.0 * mults[x] * eps_O * h0_fn * 1.0005 + 1e-4
                if me < req:
                    deficit = max(deficit, req - me)
            sh = int(math.ceil(deficit)) if deficit > 0 else 0
            ir[0] += sh; ir[1] += sh; ir[2] += sh
            tot += smat(ir)
            items.append([wi] + ir)
        if items and float(np.min(np.linalg.eigvalsh(-tot))) >= 1.0:
            return items
    return None

def sym_skip(fam, chart, lo, hi):
    """Return True if ENTIRE box [lo, hi] is outside the exact sorted simplex!"""
    if fam == "R1":
        return False  # full [0, 1]^3
    if fam == "R2":
        # 0 <= x <= y <= z <= 1: skip if lo[0] > hi[1] or lo[1] > hi[2]
        # (use strict > so shared faces are kept cleanly!)
        return (lo[0] > hi[1]) or (lo[1] > hi[2])
    if fam == "R3":
        if chart == "w1":
            # (x, y, z): 0 <= x <= y <= z <= 1
            return (lo[0] > hi[1]) or (lo[1] > hi[2])
        else:
            # (w, x, y), z=1: 0 <= x <= y <= 1
            return lo[1] > hi[2]
    return False

def solve_family_chart(args):
    fam, chart, lo_t, hi_t = args
    st = {"X": 0, "D": 0, "B": 0, "words": 0, "max_d": 0}
    def rec(lo, hi, d):
        if d > st["max_d"]: st["max_d"] = d
        if sym_skip(fam, chart, lo, hi):
            st["X"] += 1
            return ["X"]
        _, eps_O = box_q(chart, lo, hi)
        if eps_O <= 0.45:
            items = try_prune_real(fam, chart, lo, hi)
            if items is not None:
                st["D"] += 1; st["words"] += len(items)
                return ["D", items]
        ax = int(np.argmax(hi - lo))
        mid = 0.5 * (lo[ax] + hi[ax])
        hi1 = hi.copy(); lo2 = lo.copy()
        hi1[ax] = mid; lo2[ax] = mid
        st["B"] += 1
        return ["B", ax, rec(lo, hi1, d + 1), rec(lo2, hi, d + 1)]
    return rec(np.array(lo_t, float), np.array(hi_t, float), 0), st

def build_one(fam, chart, procs):
    t0 = time.time()
    leaves = []
    def pre(lo, hi, d, td=6):
        if sym_skip(fam, chart, lo, hi): return ("X",)
        if d == td:
            idx = len(leaves); leaves.append((fam, chart, tuple(lo), tuple(hi)))
            return ("L", idx)
        ax = max(range(3), key=lambda i: hi[i] - lo[i])
        mid = 0.5 * (lo[ax] + hi[ax])
        hi1 = list(hi); lo2 = list(lo); hi1[ax] = mid; lo2[ax] = mid
        return ("B", ax, pre(lo, hi1, d+1, td), pre(lo2, hi, d+1, td))
    skel = pre([0.,0.,0.], [1.,1.,1.], 0, td=6)
    with mp.Pool(procs) as pool:
        res = list(pool.map(solve_family_chart, leaves))
    tot = {"X": 0, "D": 0, "B": 0, "words": 0, "max_d": 0}
    for _, s in res:
        for k in ("X","D","B","words"): tot[k] += s[k]
        tot["max_d"] = max(tot["max_d"], s["max_d"] + 6)
    def stitch(n):
        if n[0] == "X": return ["X"]
        if n[0] == "L": return res[n[1]][0]
        return ["B", n[1], stitch(n[2]), stitch(n[3])]
    print(f"  [{fam}/{chart}] DONE in {time.time()-t0:.1f}s: {tot} (avg_w={tot['words']/max(1,tot['D']):.1f})", flush=True)
    return stitch(skel), tot

def main():
    t0 = time.time()
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    verify_symmetry_reductions()
    out = {}
    for fam, chart in [("R1", "w1"), ("R2", "w1"), ("R3", "w1"), ("R3", "z1")]:
        tree, tot = build_one(fam, chart, procs)
        out[f"{fam}_{chart}"] = {"fam": fam, "chart": chart, "stats": tot, "tree": tree}
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_real_families.json.gz")
    with gzip.open(path, "wt", encoding="utf-8") as f:
        json.dump(out, f, separators=(",", ":"))
    print(f"ALL DONE in {time.time()-t0:.1f}s! Saved {path} ({os.path.getsize(path)/1024:.1f} KB).", flush=True)

if __name__ == "__main__":
    main()
