"""Validated Taylor integrator (python-flint arb balls) for the limiting oscillator of
BOUNDED_DEFICIT.md eqs. (21)-(22) and its parameter derivatives.

State (14 components), primes are d/dr, D = d/dd0:
    q,   p = q',      q''  = (q^2 - 1)/2,             q(0) = d0, p(0) = 0
    Y,   Yp,          Y''  = q Y,                     Y(0) = 1, Yp(0) = 0     (Y = Dq)
    Z,   Zp,          Z''  = q Z + Y^2,               Z(0) = 0, Zp(0) = 0     (Z = DY)
    Z2,  Z2p,         Z2'' = q Z2 + 3 Y Z,            zero data               (Z2 = DZ)
    Z3,  Z3p,         Z3'' = q Z3 + 4 Y Z2 + 3 Z^2,   zero data               (Z3 = DZ2)
    IY, IZ, IZ2, IZ3 = int_0^r of Y, Z, Z2, Z3       (quadratures for the area integral)
Index order: q p Y Yp Z Zp Z2 Z2p Z3 Z3p IY IZ IZ2 IZ3.
The parameter d0 may be an arb ball (a box of initial data); every enclosure is then valid for
all d0 in the ball.

Method (rigorous, outward rounding is done by arb):
  * on a step [t0, t0 + h] a Picard a-priori enclosure E is found with
        X0 + [0, h] f(E)  contained in  E,
    which proves that the solution exists on the step and stays in E;
  * the solution is enclosed by the Taylor polynomial of degree N-1 with coefficients computed
    from the ball X0 (they enclose the coefficient functions for every initial state in X0),
    plus the Lagrange remainder c_N(E) s^N, where c_N(E) is the N-th Taylor coefficient
    computed by the same recursion from the box E (it encloses c_N(x) for every x in E, and the
    true remainder is c_N(x(xi)) s^N with x(xi) in E).
  * values on a time ball inside a step are obtained by evaluating this polynomial on the ball.

Nothing here is floating point except the choice of step sizes and of trial points.
"""
from flint import arb, ctx

ctx.prec = 128
NSTATE = 14


def interval(lo, hi):
    """Ball containing the real interval [lo, hi] (lo, hi arb or numbers)."""
    lo, hi = arb(lo), arb(hi)
    return lo.union(hi)


def taylor(x0, N):
    """Taylor coefficients 0..N of the solution through the state x0 (list of 14 arb)."""
    q, p, Y, Yp, Z, Zp, Z2, Z2p, Z3, Z3p, IY, IZ, IZ2, IZ3 = ([x] for x in x0)
    for k in range(N):
        qq = qY = qZ = YY = qZ2 = YZ = qZ3 = YZ2 = ZZ = 0
        for i in range(k + 1):
            j = k - i
            qi, Yi, Zi = q[i], Y[i], Z[i]
            qq += qi * q[j]
            qY += qi * Y[j]
            qZ += qi * Z[j]
            YY += Yi * Y[j]
            qZ2 += qi * Z2[j]
            YZ += Yi * Z[j]
            qZ3 += qi * Z3[j]
            YZ2 += Yi * Z2[j]
            ZZ += Zi * Z[j]
        kp1 = k + 1
        q.append(p[k] / kp1)
        p.append((qq - 1) / (2 * kp1) if k == 0 else qq / (2 * kp1))
        Y.append(Yp[k] / kp1)
        Yp.append(qY / kp1)
        Z.append(Zp[k] / kp1)
        Zp.append((qZ + YY) / kp1)
        Z2.append(Z2p[k] / kp1)
        Z2p.append((qZ2 + 3 * YZ) / kp1)
        Z3.append(Z3p[k] / kp1)
        Z3p.append((qZ3 + 4 * YZ2 + 3 * ZZ) / kp1)
        IY.append(Y[k] / kp1)
        IZ.append(Z[k] / kp1)
        IZ2.append(Z2[k] / kp1)
        IZ3.append(Z3[k] / kp1)
    return [q, p, Y, Yp, Z, Zp, Z2, Z2p, Z3, Z3p, IY, IZ, IZ2, IZ3]


def rhs(x):
    q, p, Y, Yp, Z, Zp, Z2, Z2p, Z3, Z3p, IY, IZ, IZ2, IZ3 = x
    return [p, (q * q - 1) / 2, Yp, q * Y, Zp, q * Z + Y * Y, Z2p, q * Z2 + 3 * Y * Z,
            Z3p, q * Z3 + 4 * Y * Z2 + 3 * Z * Z, Y, Z, Z2, Z3]


def _inflate(e, rel=0.25, ab=1e-30):
    return e + arb(0, float(e.rad()) * rel + abs(float(e.mid())) * 1e-12 + ab)


def apriori(x0, h):
    """Picard enclosure on [0, h]; returns E or None."""
    T = interval(0, h)
    f0 = rhs(x0)
    E = [_inflate(x0[i] + T * f0[i], rel=1.0, ab=1e-6 * float(h)) for i in range(NSTATE)]
    for _ in range(12):
        fE = rhs(E)
        En = [x0[i] + T * fE[i] for i in range(NSTATE)]
        if all(E[i].contains(En[i]) for i in range(NSTATE)):
            return En
        E = [_inflate(E[i].union(En[i]), rel=0.5) for i in range(NSTATE)]
    return None


class Step:
    __slots__ = ('t0', 'h', 'C', 'R', 'N')

    def __init__(self, t0, h, C, R, N):
        self.t0, self.h, self.C, self.R, self.N = t0, h, C, R, N

    def value(self, sigma, comps=range(NSTATE)):
        """Enclosure of the state components at local time sigma (arb ball inside [0, h])."""
        out = []
        for i in comps:
            c = self.C[i]
            acc = self.R[i]
            for k in range(self.N - 1, -1, -1):
                acc = acc * sigma + c[k]
            out.append(acc)
        return out


class Flow:
    """Validated flow from r = 0 for the initial parameter d0 (arb ball), up to r_end."""

    def __init__(self, d0, r_end, h=0.125, N=24):
        d0 = arb(d0)
        self.d0 = d0
        x = [d0, arb(0), arb(1)] + [arb(0)] * 11
        self.steps = []
        t0 = arb(0)
        r_end = float(r_end)
        tf = 0.0
        while tf < r_end - 1e-15:
            hh = min(h, r_end - tf)
            for _ in range(30):
                E = apriori(x, arb(hh))
                if E is not None:
                    break
                hh *= 0.5
            else:
                raise RuntimeError('no a-priori enclosure at t=%g' % tf)
            C = taylor(x, N - 1)
            R = [c[N] for c in taylor(E, N)]
            st = Step(arb(tf), arb(hh), C, R, N)
            self.steps.append(st)
            x = st.value(arb(hh))
            tf += hh
        self.r_end = tf

    def at(self, T, comps=range(NSTATE)):
        """Enclosure of state components for all times in the ball T (within [0, r_end]).
        All interval bookkeeping is exact (arb endpoints); the local time on each step is the
        intersection of T - t0 with [0, h], so the Taylor enclosure is used only on its step."""
        T = arb(T)
        Tlo, Thi = T.lower(), T.upper()
        res = None
        for st in self.steps:
            a, b = st.t0, st.t0 + st.h
            if b < Tlo or a > Thi:
                continue
            loc_lo = Tlo - a
            loc_hi = Thi - a
            if loc_lo < 0:
                loc_lo = arb(0)
            if loc_hi > st.h:
                loc_hi = st.h
            if loc_lo > loc_hi:
                continue
            sig = interval(loc_lo, loc_hi)
            v = st.value(sig, comps)
            res = v if res is None else [r.union(w) for r, w in zip(res, v)]
        if res is None:
            raise ValueError('time outside the integrated range')
        return res


if __name__ == '__main__':
    import time
    t = time.time()
    F = Flow(arb('-0.5'), 5.0)
    print('steps', len(F.steps), 'time %.2fs' % (time.time() - t))
    for r in ['1', '2.5', '4.99']:
        print(r, [x.str(5, radius=True) for x in F.at(arb(r))[:4]])
    # energy check: q'^2 = (d0 - q)[1 - (d0^2 + d0 q + q^2)/3]
    q, p = F.at(arb('4.99'))[:2]
    d0 = arb('-0.5')
    print('energy residual', (p * p - (d0 - q) * (1 - (d0 * d0 + d0 * q + q * q) / 3)).str(5, radius=True))
    t = time.time()
    G = Flow(arb('-0.5') + arb(0, 1e-3), 5.0)
    print('box flow time %.2fs' % (time.time() - t), [x.str(5, radius=True) for x in G.at(arb('4.99'))])
