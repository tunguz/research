// Run via verify.py. The generated header contains exact marginal bounds
// and the pointwise supports derived there from both companion planes.
// The cube and affine-support tests build on Round 32's qubit verifier.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using Int = std::int64_t;
using Wide = __int128;
using Vector = std::array<Int, 3>;
using Bits = std::vector<std::uint64_t>;
using Patch = std::array<int, 4>; // face, dyadic depth, first index, second index
using Corners = std::array<Vector, 4>;
constexpr Int scale = 16384;
constexpr Int Q = 1000000;
#include "bounds.h"

Int dot(const Vector &a, const Vector &b) { return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]; }

Wide squared(Int a) { return Wide(a) * a; }

Corners corners(Patch p, int sign = 1) {
    const auto [face, depth, i, j] = p;
    const int side = 1 << depth;
    Corners result{};
    for (int u = 0; u < 2; ++u)
        for (int v = 0; v < 2; ++v) {
            auto &x = result[2 * u + v];
            x[face] = sign * side;
            x[(face + 1) % 3] = 2 * (i + u) - side;
            x[(face + 2) % 3] = 2 * (j + v) - side;
        }
    return result;
}

// Check c + a.F > 0 for the full normalized face patch.
bool positive(const Vector &a, Int c, const Corners &points) {
    if (c <= 0) {
        for (const auto &p : points) {
            Int value = dot(a, p);
            if (value <= 0 || squared(value) <= squared(c) * dot(p, p))
                return false;
        }
        return true;
    }
    // Cauchy-Schwarz: c ||p|| >= c <p,center> / ||center||.
    Vector center{};
    for (const auto &p : points)
        for (int j = 0; j < 3; ++j)
            center[j] += p[j];
    const Int rr = dot(center, center);
    for (const auto &p : points) {
        Int value = dot(a, p);
        if (value >= 0)
            continue;
        Int x = dot(p, center);
        if (x <= 0 || squared(value) * rr >= squared(c * x))
            return false;
    }
    return true;
}

struct TraceForm {
    Vector n;
    Int t;
};

class Cover {
    std::vector<TraceForm> trace_forms;
    std::map<Patch, Bits> trace_cache;
    long long leaves = 0, pure = 0;
    int deepest = 0;
    bool above(const TraceForm &h, const Corners &points) const {
        if (h.t == 0)
            return true;
        const int sign = dot(h.n, points[0]) > 0 ? 1 : -1;
        for (const auto &p : points) {
            Int d = sign * dot(h.n, p);
            if (d <= 0 || squared(d) < squared(h.t) * dot(p, p))
                return false;
        }
        return true;
    }

    const Bits &trace_mask(Patch p) {
        auto [it, fresh] = trace_cache.try_emplace(p);
        auto &mask = it->second;
        if (!fresh)
            return mask;
        mask.resize((trace_forms.size() + 63) / 64);
        auto ps = corners(p);
        for (std::size_t i = 0; i < trace_forms.size(); ++i) {
            if (above(trace_forms[i], ps))
                mask[i / 64] |= std::uint64_t(1) << (i % 64);
        }
        return mask;
    }

    using Real = std::array<double, 3>;
    using Inequality = std::pair<Int, Vector>;
    static Real unit(Real v) {
        double r = std::sqrt(v[0] * v[0] + v[1] * v[1] + v[2] * v[2]);
        if (r < 1e-12)
            return {};
        for (auto &x : v)
            x /= r;
        return v;
    }
    static Real cross(Real a, Real b) {
        return {a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]};
    }
    static Real plus(Real a, Real b, double c) {
        return {a[0] + c * b[0], a[1] + c * b[1], a[2] + c * b[2]};
    }
    static Real center(Patch p) {
        auto ps = corners(p);
        Real m{};
        for (auto v : ps)
            for (int i = 0; i < 3; ++i)
                m[i] += v[i];
        return unit(m);
    }
    static Int floor_div(Wide a, Wide b) { return static_cast<Int>(a / b - (a % b < 0)); }
    static Int ceil_div(Wide a, Wide b) { return -floor_div(-a, b); }

    Real mean_dir{double(30*H)/(U+B), 0, double(B-U)/(U+B)};

    // True certifies the trace obstruction. Otherwise, return a pointwise
    // lower bound for the fifth ray, or the zero row if this form is unusable.
    bool test(Vector n, Int t, Inequality &row) const {
        for (auto x : n)
            if (x < -2048 || x > 2048)
                throw std::runtime_error("normal out of range");
        if (t < 0 || t > n[2])
            throw std::runtime_error("threshold out of range");
        Int de = dot(n, n) - t * t;
        if (de <= 0)
            return false;
        Int T = (n[2]+t)*X - (n[2]-t)*W - 2*n[0]*(n[0]<0 ? H:J);
        Int S = (n[2]+t)*U - (n[2]-t)*B - 30*n[0]*(n[0]<0 ? H:J);
        if (T <= 0)
            return false;
        if (S > 0 && Wide(T) * S > Wide(300) * de * Q * Q) {
            row = {1, {}};
            return true;
        }
        Int c = floor_div(Wide(scale) * T * t, Q * de);
        Vector v{};
        for (int i = 0; i < 3; i++)
            v[i] = floor_div(-Wide(scale) * T * n[i], Q * de);
        // Each vector entry rounded down has error < 1 unit of scale.
        row = {c - 3, v};
        return false;
    }
    // K = (m I + d.sigma) / scale must have tr(G^2 K) > 300.
    bool mean_ok(Int m, Vector d) const {
        for (auto x : d)
            if (x < -10000000 || x > 10000000)
                throw std::runtime_error("dual out of range");
        const Int bound = (m-d[2])*(m<d[2] ? A:U) + (m+d[2])*(m< -d[2] ? B:L)
                          + 30*d[0]*(d[0]<0 ? J:H);
        return m >= 0 && bound > 300*scale*Q;
    }
    Int intercept(Vector d) const {
        Int low = 0, high = 40 * scale;
        while (high - low > 1) {
            Int mid = (low + high) / 2;
            if (mean_ok(mid, d))
                high = mid;
            else
                low = mid;
        }
        return high;
    }
    static Int threshold(const Vector &n, const Corners &a, const Corners &b) {
        Int lo = 0, hi = n[2] + 1;
        int sa = dot(n, a[0]) >= 0 ? 1 : -1, sb = dot(n, b[0]) >= 0 ? 1 : -1;
        while (hi - lo > 1) {
            Int m = (lo + hi) / 2;
            bool good = true;
            for (int i = 0; i < 4 && good; i++)
                for (int j = 0; j < 2; j++) {
                    const auto &p = j ? b[i] : a[i];
                    Int d = (j ? sb : sa) * dot(n, p);
                    if (d <= 0 || squared(d) < squared(m) * dot(p, p)) {
                        good = false;
                        break;
                    }
                }
            if (good)
                lo = m;
            else
                hi = m;
        }
        return lo;
    }
    static std::vector<Vector> suggested(Patch a, Patch b) {
        std::array<Real, 3> axes{Real{0, 0, 1}, center(a), center(b)};
        std::vector<Vector> result;
        auto add = [&](Real s) {
            s = unit(s);
            if (s == Real{})
                return;
            if (s[2] < 0)
                for (auto &x : s)
                    x = -x;
            result.push_back(
                {std::lround(s[0] * 2048), std::lround(s[1] * 2048), std::lround(s[2] * 2048)});
        };
        for (int i : {-1, 1})
            for (int j : {-1, 1})
                add(cross(plus(axes[0], axes[1], i), plus(axes[0], axes[2], j)));
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < i; ++j)
                for (int s : {-1, 1}) {
                    auto diff = unit(plus(axes[i], axes[j], s));
                    if (diff == Real{})
                        continue;
                    Real fixed = std::abs(diff[2]) > .8 ? Real{1, 0, 0} : Real{0, 0, 1};
                    auto e = unit(cross(diff, fixed)), f = cross(diff, e);
                    for (int k = 0; k < 40; k++) {
                        double ang = 3.14159265358979323846 * k / 40;
                        Real n{};
                        for (int d = 0; d < 3; d++)
                            n[d] = e[d] * std::cos(ang) + f[d] * std::sin(ang);
                        add(n);
                    }
                }
        return result;
    }

    // Floating-point heuristics propose a slope d. Only mean_ok and
    // certify_fifth may certify it, using integers and closed patches.
    Vector fit(const std::vector<Inequality> &rows, const std::vector<Real> &cuts) const {
        static const std::vector<Real> initial = []() {
            std::vector<Real> dirs;
            for (int x = -3; x <= 3; ++x)
                for (int y = -3; y <= 3; ++y)
                    for (int z = -3; z <= 3; ++z)
                        if (std::max({std::abs(x), std::abs(y), std::abs(z)}) == 3)
                            dirs.push_back(unit({double(x), double(y), double(z)}));
            return dirs;
        }();
        auto samples = initial;
        samples.insert(samples.end(), cuts.begin(), cuts.end());
        std::vector<double> h(samples.size(), -scale / 2);
        for (std::size_t i = 0; i < samples.size(); ++i) {
            auto f = samples[i];
            for (const auto &[c, d] : rows)
                h[i] = std::max(h[i], c + d[0] * f[0] + d[1] * f[1] + d[2] * f[2]);
        }
        Real best{}, q{2.5 * scale, 0, -3 * scale};
        double bestgap = -1e99;
        for (int it = 0; it < 170; it++) {
            std::size_t j = 0;
            double worst = 1e99;
            for (std::size_t i = 0; i < samples.size(); i++) {
                auto f = samples[i];
                double val = h[i] - q[0] * f[0] - q[1] * f[1] - q[2] * f[2];
                if (val < worst) {
                    worst = val;
                    j = i;
                }
            }
            for (int i = 0; i < 3; i++)
                worst += mean_dir[i] * q[i];
            if (worst > bestgap) {
                best = q;
                bestgap = worst;
            }
            for (int k = 0; k < 3; k++)
                q[k] -= (samples[j][k] - mean_dir[k]) * (2.5 * scale / (1 + it * .16));
        }
        return {std::lround(best[0]), std::lround(best[1]), std::lround(best[2])};
    }
    static bool certify_fifth(const std::vector<Inequality> &rows, const Vector &q, Patch p, int sign,
                              int remaining, Real &miss) {
        auto ps = corners(p, sign);
        for (const auto &[c, v] : rows)
            if (positive({v[0] - q[0], v[1] - q[1], v[2] - q[2]}, c, ps))
                return true;
        if (!remaining) {
            miss = {};
            for (auto point : ps)
                for (int j = 0; j < 3; j++)
                    miss[j] += point[j];
            miss = unit(miss);
            return false;
        }
        auto [f, d, i, j] = p;
        for (int u = 0; u < 2; u++)
            for (int v = 0; v < 2; v++)
                if (!certify_fifth(rows, q, {f, d + 1, 2 * i + u, 2 * j + v}, sign, remaining - 1,
                                   miss))
                    return false;
        return true;
    }

    bool adaptive(Patch a, Patch b) {
        auto ca = corners(a), cb = corners(b);
        std::vector<Inequality> rows{{0, {0, 0, 0}}};
        // If F_z=(|r|^2-|p|^2)/s, the new bounds have slope (tau+k)/2.
        for (auto [k,ct] : coupled) {
            Int c = floor_div(scale*(ct-10*k),20);
            Int z = floor_div(scale*(ct+10*k),20);
            rows.push_back({c-1,{0,0,z}});
        }
        for (auto n : suggested(a, b)) {
            Int t = threshold(n, ca, cb);
            Inequality row{};
            if (!above({n, t}, ca) || !above({n, t}, cb))
                throw std::runtime_error("invalid adaptive threshold");
            if (test(n, t, row))
                return true;
            if (row.first || row.second != Vector{})
                rows.push_back(row);
        }
        if (a[1] + b[1] < 7)
            return false;
        std::sort(rows.begin(), rows.end(), [](auto a, auto b) { return a.first > b.first; });
        std::vector<Real> cuts;
        for (int it = 0; it < (a[1] + b[1] >= 11 ? 6 : 1); it++) {
            auto w = fit(rows, cuts);
            Int m = intercept(w);
            if (!mean_ok(m, w))
                continue;
            auto tested = rows;
            for (auto &row : tested)
                row.first -= m;
            bool ok = true;
            for (int face = 0; face < 3; face++)
                for (int sign : {-1, 1}) {
                    Real miss{};
                    if (!certify_fifth(tested, w, {face, 0, 0, 0}, sign, 8, miss)) {
                        Real best = miss;
                        double low = 1e100;
                        for (double step : {.12, .045, .015, .005, .0015}) {
                            Real orig = best;
                            for (int axis = 0; axis < 3; axis++)
                                for (int sign : {-1, 1}) {
                                    Real sample = orig;
                                    sample[axis] += sign * step;
                                    sample = unit(sample);
                                    double gap = -1e99;
                                    for (auto &[c, v] : tested)
                                        gap = std::max(gap, c + sample[0] * (v[0] - w[0]) +
                                                                sample[1] * (v[1] - w[1]) +
                                                                sample[2] * (v[2] - w[2]));
                                    if (gap < low) {
                                        low = gap;
                                        best = sample;
                                    }
                                }
                        }
                        cuts.push_back(miss);
                        cuts.push_back(best);
                        ok = false;
                    }
                }
            if (ok) {
                ++pure;
                return true;
            }
        }
        return false;
    }
    void visit(Patch a, Patch b) {
        auto &x = trace_mask(a);
        auto &y = trace_mask(b);
        for (size_t i = 0; i < x.size(); ++i)
            if (x[i] & y[i]) {
                ++leaves;
                return;
            }
        if (adaptive(a, b)) {
            ++leaves;
            return;
        }
        if (a[1] > b[1])
            std::swap(a, b);
        auto [f, d, i, j] = a;
        if (d>=10) {
            for (auto pp : {a, b})
                for (auto q : pp)
                    std::cerr << q << " ";
            std::cerr << " miss at " << leaves << " pure " << pure << "\n";
            throw std::runtime_error("uncovered");
        }
        deepest = std::max(deepest, d + 1 + b[1]);
        for (int u = 0; u < 2; ++u)
            for (int v = 0; v < 2; ++v)
                visit(b, {f, d + 1, 2 * i + u, 2 * j + v});
    }

  public:
    void run() {
        constexpr int K = 10;
        for (int x = -K; x <= K; x++)
            for (int y = -K; y <= K; y++)
                for (int z = 0; z <= K; z++) {
                    if (std::max({abs(x), abs(y), z}) != K)
                        continue;
                    Vector n{128 * x, 128 * y, 128 * z};
                    Int u = n[2] - (x == 0 && y == 0), left = -1;
                    Inequality row;
                    if (!test(n, u, row))
                        continue;
                    while (u - left > 1) {
                        Int t = (u + left) / 2;
                        if (test(n, t, row))
                            u = t;
                        else
                            left = t;
                    }
                    if (!test(n, u, row))
                        throw std::runtime_error("invalid cached witness");
                    trace_forms.push_back({n, u});
                }
        for (int i = 0; i < 3; i++)
            for (int j = 0; j <= i; j++)
                visit({i, 0, 0, 0}, {j, 0, 0, 0});
        std::cout << "PASS same-outcome cover, " << leaves << " axis pairs, "
                  << pure << " via the pure fifth test, max combined depth " << deepest << "\n";
    }
};

int main() {
    try {
        Cover().run();
    } catch (const std::exception& e) {
        std::cerr << e.what() << "\n";
        return 1;
    }
}
