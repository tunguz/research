// Directed double-null Picard enclosure. Compiled by bondi_stage4_fast_null.py.
#include <algorithm>
#include <cfenv>
#include <cmath>
#include <limits>
#include <vector>
#pragma STDC FENV_ACCESS ON

namespace {
static_assert(std::numeric_limits<double>::is_iec559 &&
              std::numeric_limits<double>::digits == 53);
struct I {
    double n = 0., p = 0.; // [-n,p] under FE_UPWARD
    bool valid() const { return std::isfinite(n) && std::isfinite(p) && -n <= p; }
    bool contains(I x) const { return valid() && x.valid() && n >= x.n && p >= x.p; }
    I hull(I x) const { return {std::max(n, x.n), std::max(p, x.p)}; }
    I partial() const { return {std::max(n, 0.), std::max(p, 0.)}; }
    I inv() const { return {-1. / p, 1. / (-n)}; } // caller checks positivity
    I widen() const {
        // A proposal only. Its actual inclusion must pass below.
        double d = 0.015625 + std::max(n, p) * 0.0625;
        return {n + d, p + d};
    }
};
inline I operator+(I x, I y) { return {x.n + y.n, x.p + y.p}; }
inline I operator-(I x, I y) { return {x.n + y.p, x.p + y.n}; }
inline I operator-(I x) { return {x.p, x.n}; }
inline I operator*(double a, I y) {
    // Both stored endpoints must round upwards, also for the two -2 slopes.
    return a >= 0. ? I{a * y.n, a * y.p} : I{(-a) * y.p, (-a) * y.n};
}
// Multiplication by a positive interval on the left.
inline I pos(I x, I y) {
    return {(y.n > 0. ? x.p : -x.n) * y.n, (y.p > 0. ? x.p : -x.n) * y.p};
}
inline I operator*(I x, I y) {
    if (x.n <= 0.)
        return pos(x, y);
    if (x.p <= 0.)
        return -pos(-x, y);
    if (y.n <= 0.)
        return pos(y, x);
    if (y.p <= 0.)
        return -pos(-y, x);
    return {std::max(x.n * y.p, x.p * y.n), std::max(x.p * y.p, x.n * y.n)};
}
inline I lapse(I q) {
    // |t| <= 2^-13, exp(t)-1-t in t^2/2 * (1 +/- 2^-12)
    // by Taylor's theorem with real Lagrange remainder.
    const double l = q.n * 0x1p-16, h = q.p * 0x1p-16;
    double a = (-1. + l) + ((-l) * l) * (0.5 - 0x1p-13);
    double b = (1. + h) + (h * h) * (0.5 + 0x1p-13);
    for (int i = 0; i < 16; i++) {
        a = (-a) * a;
        b = b * b;
    }
    return {a, b};
}
struct State {
    I s, j, v, q;
};
inline State widen(State a) { return {a.s.widen(), a.j.widen(), a.v.widen(), a.q.widen()}; }
inline bool contains(State a, State b) {
    return a.s.contains(b.s) && a.j.contains(b.j) && a.v.contains(b.v) && a.q.contains(b.q);
}
inline State hull(State a, State b) {
    return {a.s.hull(b.s), a.j.hull(b.j), a.v.hull(b.v), a.q.hull(b.q)};
}
inline State forward(State x, I t, State f) {
    return {x.s + pos(t, f.s), x.j + pos(t, f.j), x.v + pos(t, f.v), x.q + pos(t, f.q)};
}
struct Prefix {
    I h, z, q;
};

int march(int count, int steps, const double *data, const double *mesh, double *out) {
    auto at = [&](int k) { return I{-mesh[2 * k], mesh[2 * k + 1]}; };
    const I a = at(0), dt = at(1), dv = at(2), p = at(3), p2 = at(4);
    if (!(a.n < 0. && dt.n < 0. && dv.n < 0.))
        return 5;
    const I segment{0., dt.p};
    std::vector<State> state(count), slopes(count);
    for (int i = 0; i < count; i++) {
        auto x = [&](int k) {
            return I{-data[2 * k * count + i], data[(2 * k + 1) * count + i]};
        };
        state[i] = {x(0), x(1), x(2), x(3)};
    }
    unsigned positive = 0;
    double positive_s = 1., min_s = 1.;
    for (int k = 1; k <= steps; k++) {
        const I inner = a - (static_cast<double>(k) * dt).hull(static_cast<double>(k - 1) * dt);
        if (inner.n >= 0.)
            return 6;
        Prefix prefix{inner, inner * p, -(2. * (inner * p2))};
        for (int i = 0; i < count; i++) {
            // All preceding radial bins are already enclosed for this entire
            // time slab. Only the current bin needs a local Picard inclusion.
            const bool last = i + 1 == count;
            State x = state[i], f = widen(slopes[i]);
            for (int attempt = 0;; attempt++) {
                if (attempt > 12)
                    return 7;
                const State tube = forward(x, segment, f);
                if (!(tube.s.n < 0. && tube.q.n <= 8. && tube.q.p <= 8.))
                    return 8;
                const I inv = tube.s.inv(), g = lapse(tube.q);
                const I dh = pos(dv, 0.25 * g);
                const I h = last ? prefix.h : prefix.h + dh.partial();
                const I dz = pos(dv, pos(h, pos(inv, tube.v)));
                const I z = last ? prefix.z : prefix.z + dz.partial();
                const I angular =
                    pos(inv, 0.5 * g - 2. * pos(h, pos(inv, tube.j)) - 4. * (z * tube.v));
                const I dq = pos(dv, angular);
                const I b = last ? prefix.q : prefix.q + dq.partial();
                const State actual{-(2. * h), -(0.25 * g), -pos(inv, tube.j * z), b};
                if (contains(f, actual)) {
                    if (!last)
                        prefix = {prefix.h + dh, prefix.z + dz, prefix.q + dq};
                    state[i] = forward(x, dt, actual);
                    slopes[i] = actual;
                    min_s = std::min(min_s, -tube.s.n);
                    break;
                }
                f = widen(hull(f, actual));
            }
        }
        const State end = state.back();
        if (end.j.n < 0.) {
            positive = k;
            positive_s = end.s.p;
        }
        if (end.j.p < 0.) {
            out[0] = positive;
            out[1] = k;
            out[2] = -end.s.n;
            out[3] = positive_s;
            out[4] = min_s;
            out[5] = end.j.p;
            return 0;
        }
    }
    return 9;
}
} // namespace
extern "C" int crossing(int count, int steps, const double *data, const double *mesh,
                        double *out) {
    if (count < 2 || count > 1048577 || steps <= 0 || steps > 1048576)
        return 1;
    fenv_t saved;
    if (feholdexcept(&saved))
        return 2;
    int code = 3;
    if (!fesetround(FE_UPWARD)) {
        volatile double one = 1., tiny = 0x1p-54,
                        sub = std::numeric_limits<double>::denorm_min();
        if (one + tiny > one && -one - tiny == -one && sub > 0. && sub * 0.5 == sub &&
            2. * sub > sub) {
            try {
                code = march(count, steps, data, mesh, out);
            } catch (...) {
                code = 10;
            }
            if (fetestexcept(FE_INVALID | FE_DIVBYZERO | FE_OVERFLOW))
                code = 11;
        }
    }
    if (fesetenv(&saved))
        return 4;
    return code;
}
