#pragma once
// Unit-slope B and C caps. The caller provides D, tsqrt, tnorm, tinflate
// and tup. See TAIL_FACES.md section 4 and tilt_cap.md for the majorant.
#include <array>
#include <stdexcept>

template <class D> std::array<D, 5> capjet(int face, D m, D t, bool vertex = false) {
    const bool large = vertex && face >= 2;
    if (large) face -= 2;
    if (face != 0 && face != 1)
        throw std::runtime_error("unknown cap face");

    constexpr double x = 0.125;
    // Coefficients in z=x_actual/x of G/m, Q/x_actual and W/m.
    std::array<D, 67> g{};
    std::array<D, 68> q{};
    std::array<D, 65> w{};
    const D one(1), two(2), xm = D(x) * m;
    const D P = large ? D(face)*t/two : D(face);
    const D D0 = large ? one : D(face == 0 ? 1 : 2) * t;
    g[0] = large ? D(1 - face)*t : D(1 - face);
    g[1] = D(x) * (P - two * g[0] * (one - m * g[0]));
    const D y0 = D0 - two * (one - m * g[0]) * (P - g[0]);
    q[0] = one;
    q[1] = D(x) * (D(3) * m * g[0] - one);
    const double A = tup(tnorm(m));

    for (int n = 0; n <= 64; ++n) {
        D y = y0;
        if (n > 0) {
            D acc{};
            for (int j = 0; j < n; ++j)
                acc = acc + g[j] * w[n - 1 - j];
            y = xm * acc / D(n);
        }
        g[n + 2] = D(x * x) * y / D((n + 1) * (n + 2));
        q[n + 2] = D(6) * xm * g[n + 1] / D((n + 2) * (n + 3));
        D v = D(-10) * y;
        for (int j = 1; j <= n; ++j)
            v = v - D(n + 3 + 2 * j) * (q[j] * w[n - j]);
        w[n] = v / D(n + 3);

        if (n != 36 && n != 48 && n != 56 && n != 64)
            continue;
        q[n + 3] = D(6) * xm * g[n + 2] / D((n + 3) * (n + 4));

        // Known high-degree convolutions. Only nonnegative sums and
        // products are used here. The weights majorize all n'>n.
        double G = 0, Q = 0, W = 0, RG = 0, RQ = 0;
        for (int j = 0; j <= n + 2; ++j) {
            if (j <= n)
                W = tup(W + tnorm(w[n - j]));
            const double gj = tnorm(g[j]);
            const double qj = tup(tnorm(q[j + 1]) * (1 + 2. * (j + 1) / (n + 4)));
            G = tup(G + gj);
            Q = tup(Q + qj);
            RG = tup(RG + gj * W);
            RQ = tup(RQ + qj * W);
        }
        if (!(Q < 0.99))
            continue;

        // Seek a componentwise supersolution for Y, W, g and q.
        // Q only enters a denominator when guessing the first bound.
        double ew = tup(2 * (RQ + 10 * x * A * RG / ((n + 1) * (n + 4))) / (1 - Q));
        double eg = 0, eq = 0;
        bool proved = false;
        for (int i = 0; i < 16; ++i) {
            const double ey = tup(1.25 * x * A * (RG + G * ew) / (n + 1));
            eg = tup(x * x * ey / ((n + 2) * (n + 3)));
            eq = tup(6 * x * A * eg / ((n + 4) * (n + 5)));
            const double by = tup(x * A * (RG + G * ew + eg * (W + ew)) / (n + 1));
            const double bw = tup(RQ + 10 * ey / (n + 4) + Q * ew + 3 * eq * (W + ew));
            if (ey >= by && ew >= bw && ey < 1e100 && ew < 1e100 &&
                eg < 1e100 && eq < 1e100) {
                proved = true;
                break;
            }
            ew = tup(1.5 * bw);
        }
        if (!proved)
            continue;
        const double ed = tup((n + 3) * eg), er = tup((n + 5) * eq);
        if (n != 64 && (ed > 1e-23 || er > 1e-23))
            continue;

        D Gs{}, Ds{}, Qs{}, Rs{};
        for (int j = 0; j <= n + 2; ++j) {
            Gs = Gs + g[j];
            Ds = Ds + D(j) * g[j];
        }
        for (int j = 0; j <= n + 3; ++j) {
            Qs = Qs + q[j];
            Rs = Rs + D(j + 1) * q[j];
        }
        tinflate(Gs, eg);
        tinflate(Ds, ed);
        tinflate(Qs, eq);
        tinflate(Rs, er);

        // R,p,L,H in the time of TAIL_FACES (dt/dx=sqrt(2/Q)).
        // Gs=G/m, Ds=x*G_x/m, Qs=Q/x, Rs=Q_x at x=1/8.
        const D actualQ = D(x) * Qs;
        const D sq = tsqrt(two * actualQ);
        const D V = sq * Ds / (D(2 * x) * Gs);
        const D R = Rs / (two * sq);
        const D p = V + two * (Rs - D(x + (face == 0 ? -0.5 : -2.0))) / (D(3) * sq);
        const D H = p - D(3) * V;
        if (vertex) {
            // GP = A x^k phi. Compute phi using the logarithmic flux.
            const int k = face + 1, last = n + 3;
            std::array<D, 68> phi{}, a{};
            phi[0] = one;
            for (int j = 1; j <= last; ++j) {
                a[j] = (D(2 * (j + 1) - 3 * k) * q[j] - D(j == 1 ? 2 * x : 0)) / D(3);
                for (int i = 1; i <= j; ++i)
                    phi[j] = phi[j] + (a[i] - D(j - i) * q[i]) * phi[j - i];
                phi[j] = phi[j] / D(j);
            }
            double acc = 0, tail = 0, mass = 0;
            D F = phi[0];
            for (int j = 1; j <= last; ++j) {
                F = F + phi[j];
                acc = tup(acc + tnorm(phi[last + 1 - j]));
                const double v = tup(tnorm(q[j]) + tnorm(a[j]) / (last + 1));
                mass = tup(mass + v);
                tail = tup(tail + v * acc);
            }
            double rest = tup(eq + (2 * er + 6 * eq) / (3 * (last + 1)));
            mass = tup(mass + rest);
            if (!(mass < .95))
                throw std::runtime_error("flux denominator");
            tinflate(F, tup((tail + rest * (1 + acc)) / (1 - mass)));
            const D L = t * D(face == 0 ? 2 * x : (large ? x * x / 4 : x * x)) * F / (Gs * Gs);
            return {R, p, L, H, actualQ};
        }
        const D L = D(4) - D(6) * m * Gs + D(4) * R * p
                    - two * (p * p + p * H + H * H) / D(3);
        return {R, p, L, H, actualQ};
    }
    throw std::runtime_error("capjet series majorant failed");
}
