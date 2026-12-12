// Closed cube-face cover of two old qubit axes and a projected fifth outcome.
// Adapted from Round 39. The Python driver supplies directed bounds in
// millionths. The floating point code only proposes candidate witnesses.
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
// FAST only changes the suggested directions and the order of exact checks.
// Reuse the previous successful slope on neighboring axis pairs.
#ifdef FAST
constexpr bool fast = true;
#else
constexpr bool fast = false;
#endif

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

// Reuse face geometry for every inequality tested on the same fifth patch.
struct FifthFace {
    const Corners &points;
    std::array<Int, 4> norms, projections;
    Int rr;
    explicit FifthFace(const Corners &ps) : points(ps) {
        Vector center{};
        for (const auto &p : points)
            for (int j = 0; j < 3; ++j)
                center[j] += p[j];
        rr = dot(center, center);
        for (int i = 0; i < 4; ++i) {
            norms[i] = dot(points[i], points[i]);
            projections[i] = dot(points[i], center);
        }
    }

    // Strict positivity of c + a.F on the full normalized face.
    bool positive(const Vector &a, Int c) const {
        if (c <= 0) {
            for (int i = 0; i < 4; ++i) {
                Int value = dot(a, points[i]);
                if (value <= 0 || squared(value) <= squared(c)*norms[i])
                    return false;
            }
        } else {
            // c ||p|| >= c <p,center> / ||center||.
            for (int i = 0; i < 4; ++i) {
                Int value = dot(a, points[i]);
                if (projections[i] <= 0 ||
                    (value < 0 && squared(value)*rr >= squared(c*projections[i])))
                    return false;
            }
        }
        return true;
    }
};

struct TraceForm {
    Vector n;
    Int t;
};

class Cover {
    std::vector<TraceForm> trace_forms;
    std::map<Patch, Bits> trace_cache;
    // Only this prefix of the mask can give immediate trace contradictions
    // (or discharge a local subproblem). Later bits only enable extra rows.
    std::size_t ordinary_words = 0;
    long long leaves = 0, pure = 0, calls = 0;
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
    static Int floor_div(Int a, Int b) { return (a < 0 ? a - (b - 1) : a) / b; }

    static constexpr Int Q = 1000000;
    // With a local cap the terminal choices are ordinary trace witnesses
    // or local forms. Otherwise we also test the entire fifth sphere.
    bool local = false;
    std::vector<Inequality> extra;
    struct Layer {
        Int alpha, radius;
        std::size_t start;
        std::vector<Inequality> rows;
    };
    static std::vector<Inequality> read_rows(int count) {
        if (count < 0 || count > 1000)
            throw std::runtime_error("invalid support count");
        std::vector<Inequality> rows;
        for (int i = 0; i < count; ++i) {
            Int slope, ct;
            if (!(std::cin >> slope >> ct) || slope <= 0 || slope > 2000 || ct <= 0 || ct > 1000)
                throw std::runtime_error("invalid support");
            Int c = floor_div(scale * (ct - 100 * slope), 200);
            Int v = floor_div(scale * (ct + 100 * slope), 200);
            rows.push_back({c - 1, {0, 0, v}});
        }
        return rows;
    }
    std::vector<Layer> layers;
    Real mean_dir{};
    Int X, W, U, L, A, B, H, J, E, J0, J1, dh, dh1, dx, dx1, du, du1, dj, dj1;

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
        Int a = n[2] + t, b = n[2] - t, x = n[0];
        // Simultaneous lower bound on the excess diagonal and the correlated
        // change of the real coupling, optimized over the common segment.
        Int g = std::min(Int(0), a * dx + 2 * x * (x < 0 ? dh1 : dh));
        Int T = a * X - b * W - 2 * x * (x < 0 ? H : J) + g;
        Int g2 = std::min(Int(0), a * du + 2 * x * (x < 0 ? dj1 : dj));
        Int S = a * U - b * B - 2 * x * (x < 0 ? J0 : J1) + g2
                - 2 * E * std::max(Int(0), n[1]);
        if (T <= 0)
            return false;
        if (S > 0 && Wide(T) * S > Wide(300) * de * Q * Q) {
            row = {1, {}};
            return true;
        }
        Int c = floor_div(scale * T * t, Q * de);
        Vector v{};
        for (int i = 0; i < 3; i++)
            v[i] = floor_div(-scale * T * n[i], Q * de);
        // Each vector entry rounded down has error < 1 unit of scale.
        row = {c - 3, v};
        return false;
    }
    // K = (m I + d.sigma) / scale must have tr(G^2 K) > 300.
    bool mean_ok(Int m, Vector d) const {
        for (auto x : d)
            if (x < -10000000 || x > 10000000)
                throw std::runtime_error("dual out of range");
        Int g = std::min(Int(0), (m - d[2]) * (m < d[2] ? du1 : du)
                                  - 2 * d[0] * (d[0] > 0 ? dj1 : dj));
        Int value = (m - d[2]) * (m < d[2] ? A : U) + (m + d[2]) * (m < -d[2] ? B : L)
                    + 2 * d[0] * (d[0] < 0 ? J1 : J0) - 2 * E * std::max(Int(0), -d[1]) + g;
        return m >= 0 && value > 300 * scale * Q;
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
    // Largest integer threshold below every signed projection. Find the
    // least squared ratio without division, then check the root in integers.
    static Int threshold(const Vector &n, const Corners &a, const Corners &b) {
        Int num = n[2]*n[2], den = 1;
        if (num == 0)
            return 0;
        for (auto patch : {&a, &b}) {
            const Int sign = dot(n, patch->front()) > 0 ? 1 : -1;
            for (const auto &p : *patch) {
                Int d = sign * dot(n, p);
                if (d <= 0)
                    return 0;
                Int v = d*d, w = dot(p, p);
                if (Wide(v)*den < Wide(num)*w) {
                    num = v;
                    den = w;
                }
            }
        }
        Int t = static_cast<Int>(std::sqrt(double(num)/den));
        while (t*t*den > num)
            --t;
        while ((t+1)*(t+1)*den <= num)
            ++t;
        return t;
    }
    static Real corner(Patch p, Real n) {
        double worst = 1.e60;
        Real best{}, mid = center(p);
        double sign = (mid[0] * n[0] + mid[1] * n[1] + mid[2] * n[2]) < 0 ? -1 : 1;
        for (auto g : corners(p)) {
            auto c = unit({double(g[0]), double(g[1]), double(g[2])});
            double v = sign * (c[0] * n[0] + c[1] * n[1] + c[2] * n[2]);
            if (v < worst) {
                worst = v;
                best = c;
            }
        }
        return best;
    }
    static std::vector<Vector> suggested(Patch a, Patch b, int divisions) {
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
            for (int j : {-1, 1}) {
                auto n = cross(plus(axes[0], axes[1], i), plus(axes[0], axes[2], j));
                add(n);
                for (int it = 0; it < 2; it++) {
                    auto x = corner(a, n), y = corner(b, n);
                    n = cross(plus(axes[0], x, i), plus(axes[0], y, j));
                    add(n);
                }
            }
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < i; ++j)
                for (int s : {-1, 1}) {
                    auto diff = unit(plus(axes[i], axes[j], s));
                    if (diff == Real{})
                        continue;
                    Real fixed = std::abs(diff[2]) > .8 ? Real{1, 0, 0} : Real{0, 0, 1};
                    auto e = unit(cross(diff, fixed)), f = cross(diff, e);
                    for (int k = 0; k < divisions; k++) {
                        double ang = 3.14159265358979323846 * k / divisions;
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
    Vector fit(const std::vector<Inequality> &rows, const std::vector<Real> &cuts, std::vector<double> &h) const {
        static const std::vector<Real> initial = []() {
            std::vector<Real> dirs;
            constexpr int N = fast ? 1 : 3;
            for (int x = -N; x <= N; ++x)
                for (int y = -N; y <= N; ++y)
                    for (int z = -N; z <= N; ++z)
                        if (std::max({std::abs(x), std::abs(y), std::abs(z)}) == N)
                            dirs.push_back(unit({double(x), double(y), double(z)}));
            return dirs;
        }();
        auto samples = initial;
        samples.insert(samples.end(), cuts.begin(), cuts.end());
        std::size_t start = h.size();
        h.resize(samples.size(), -scale / 2);
        for (std::size_t i = start; i < samples.size(); ++i) {
            auto f = samples[i];
            for (const auto &[c, d] : rows)
                h[i] = std::max(h[i], c + d[0] * f[0] + d[1] * f[1] + d[2] * f[2]);
        }
        Real best{}, q = fast ? Real{double(prev[0]), double(prev[1]), double(prev[2])}
                              : Real{2.5 * scale, 0, -3 * scale};
        double bestgap = -1e99;
        for (int it = 0; it < (fast ? 40 : 115); it++) {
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
                q[k] -= (samples[j][k] - mean_dir[k]) * (fast ? 1.5 * scale / (1 + it * .25)
                                                              : 2.5 * scale / (1 + it * .16));
        }
        return {std::lround(best[0]), std::lround(best[1]), std::lround(best[2])};
    }
    static bool certify_fifth(const std::vector<Inequality> &rows, const Vector &q, Patch p, int sign,
                              int remaining, Real &miss) {
        auto ps = corners(p, sign);
        FifthFace patch(ps);
        for (const auto &[c, v] : rows)
            if (patch.positive({v[0] - q[0], v[1] - q[1], v[2] - q[2]}, c))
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

    Vector prev{41000, 0, -49152};
    bool quick(const std::vector<Inequality> &rows, Vector v) {
        Int m = intercept(v);
        if (!mean_ok(m, v))
            return false;
        auto tested = rows;
        for (auto &row : tested)
            row.first -= m;
        Real miss;
        for (int face : {2, 0, 1})
            for (int sign : {1, -1})
                if (!certify_fifth(tested, v, {face, 0, 0, 0}, sign, 8, miss))
                    return false;
        ++pure;
        return true;
    }
    bool adaptive(Patch a, Patch b) {
        auto ca = corners(a), cb = corners(b);
        auto rows = extra;
        if (!layers.empty()) {
            const auto &x = trace_mask(a);
            const auto &y = trace_mask(b);
            // All local masks here have 128 directions in two full words.
            for (const auto &layer : layers) {
                std::size_t i = layer.start;
                if ((x[i] & y[i]) || (x[i+1] & y[i+1])) {
                    rows.insert(rows.end(), layer.rows.begin(), layer.rows.end());
                    break;
                }
            }
        }
        int depth = a[1] + b[1];
        int divisions = fast ? (depth < 14 ? 8 : 20) : 40;
        for (auto n : suggested(a, b, divisions)) {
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
        ++calls;
        if (quick(rows, prev))
            return true;
        std::sort(rows.begin(), rows.end(), [](auto a, auto b) { return a.first > b.first; });
        std::vector<Real> cuts;
        std::vector<double> evaluated;
        int attempts = fast ? (depth >= 14 ? 7 : depth >= 11 ? 3 : 1) : (depth >= 11 ? 5 : 1);
        for (int it = 0; it < attempts; it++) {
            auto w = fit(rows, cuts, evaluated);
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
                prev = w;
                ++pure;
                return true;
            }
        }
        return false;
    }
    void visit(Patch a, Patch b) {
        auto &x = trace_mask(a);
        auto &y = trace_mask(b);
        for (size_t i = 0; i < ordinary_words; ++i)
            if (x[i] & y[i]) {
                ++leaves;
                return;
            }
        if (!local && adaptive(a, b)) {
            ++leaves;
            return;
        }
        if (a[1] > b[1])
            std::swap(a, b);
        auto [f, d, i, j] = a;
        if (d >= 11) {
            for (auto pp : {a, b})
                for (auto q : pp)
                    std::cerr << q << " ";
            std::cerr << " miss at " << leaves << " pure " << pure << " calls " << calls << "\n";
            throw std::runtime_error("uncovered");
        }
        deepest = std::max(deepest, d + 1 + b[1]);
        for (int u = 0; u < 2; ++u)
            for (int v = 0; v < 2; ++v)
                visit(b, {f, d + 1, 2 * i + u, 2 * j + v});
    }

  public:
    void run() {
        if (!(std::cin >> X >> W >> U >> L >> A >> B >> H >> J >> E
                      >> J0 >> J1 >> dh >> dh1 >> dx >> dx1))
            throw std::runtime_error("missing marginal bounds");
        if (X < 4 * Q || X > 8 * Q || W < 7 * Q || W > 11 * Q ||
            U < 22 * Q || A < U || A > 65 * Q || L < 60 * Q || B < L || B > 110 * Q ||
            H < 0 || J < H || J > 3 * Q || E < 0 || E > 4 * Q ||
            J0 < -4 * Q || J1 < J0 || J1 > 45 * Q || dh < -2 * Q || dh1 < dh || dh1 > 2 * Q ||
            dx < -Q || dx1 < dx || dx1 > Q)
            throw std::runtime_error("invalid marginal bounds");
        mean_dir = {double(2 * J0) / (U + B), 0, double(B - U) / (U + B)};
        // Four zero correlation bounds recover the ordinary endpoint
        // arithmetic used on the intermediate k band.
        int a, z;
        if (!(std::cin >> a >> z))
            throw std::runtime_error("missing cap parameters");
        du = 11 * dx;
        du1 = 11 * dx1;
        dj = 11 * dh;
        dj1 = 11 * dh1;
        if (a == -1) {
            if (!(std::cin >> du >> du1 >> dj >> dj1) || du < -30*Q || du1 < du ||
                du1 > 30*Q || dj < -40*Q || dj1 < dj || dj1 > 40*Q)
                throw std::runtime_error("invalid second-moment correction");
            a = 0;
        }
        local = a != 0;
        if (local) {
            // L_ii = a/100, L_ww = -1, |L_iw| <= z/100.
            if (a <= 0 || a >= 100 || z < 0 || z > 100)
                throw std::runtime_error("invalid local bounds");
            for (int i = 0; i < 180; i++) {
                double arg = i * 3.141592653589793 / 90;
                Int x = Int(z * 200 * std::cos(arg)), y = Int(z * 200 * std::sin(arg));
                if (squared(x) + squared(y) > squared(200 * z))
                    throw std::runtime_error("local witness too large");
                trace_forms.push_back({{x, y, -100 * (100 + a)}, 100 * (100 - a)});
            }
            // Additional proposed ordinary forms with n_z = t.
            for (int j = 0; j < 288; j++) {
                double arg = j * 3.141592653589793 / 144;
                auto dir = [&](int m) {
                    return Vector{Int(m * std::cos(arg)), Int(m * std::sin(arg)), 1024};
                };
                int lo = 0, hi = 2048;
                Inequality row;
                while (hi - lo > 1) {
                    int m = (lo + hi) / 2;
                    if (test(dir(m), 1024, row))
                        lo = m;
                    else
                        hi = m;
                }
                if (lo > 10 && test(dir(lo), 1024, row))
                    trace_forms.push_back({dir(lo), 1024});
            }
        } else {
            // Optional additional trace witnesses verified by the caller.
            if (z < 0 || z > 100000)
                throw std::runtime_error("invalid trace list size");
            for (int i = 0; i < z; ++i) {
                Vector n;
                Int t;
                if (!(std::cin >> n[0] >> n[1] >> n[2] >> t) || t < 0 || t > Q)
                    throw std::runtime_error("invalid trace threshold");
                for (auto a : n)
                    if (a < -Q || a > Q)
                        throw std::runtime_error("invalid trace direction");
                trace_forms.push_back({n,t});
            }
            extra.push_back({0, {0, 0, 0}});
            // Equatorial envelope. Use the minimum over the full interval.
            const Int hmin = std::max(Int(0),H+std::min(Int(0),dh));
            for (auto pair : {std::pair<Int,Int>{5,0}, {4,3},{4,-3},{0,5},{0,-5},{-3,4},{-3,-4}}) {
                extra.push_back({-2,{floor_div(scale*hmin*(5+pair.first),5*Q),
                                     floor_div(scale*hmin*pair.second,5*Q),0}});
            }
            // Each pair proved in supports.py gives an axial row
            // from 300 |f_v|^2 >= (ct/100) R^2 - slope P^2.
            int lines, layer_count;
            if (!(std::cin >> lines))
                throw std::runtime_error("missing support count");
            auto common = read_rows(lines);
            extra.insert(extra.end(), common.begin(), common.end());
            if (!(std::cin >> layer_count) || layer_count < 0 || layer_count > 100)
                throw std::runtime_error("invalid layer count");
            for (int i = 0; i < layer_count; ++i) {
                Int alpha, rad;
                int count;
                if (!(std::cin >> alpha >> rad >> count) || alpha <= 0 || alpha >= 100 ||
                    rad < 0 || rad > 100 || count < 1)
                    throw std::runtime_error("invalid conditional cap");
                layers.push_back({alpha, rad, 0, read_rows(count)});
            }
            std::cin >> std::ws;
            if (!std::cin.eof())
                throw std::runtime_error("invalid tail");
        }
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
        ordinary_words = (trace_forms.size() + 63) / 64;
        if (!layers.empty()) {
            // Pad with an impossible threshold so that conditional caps
            // start at a word boundary. They never count as trace tests.
            while (trace_forms.size() % 64)
                trace_forms.push_back({{0, 0, 0}, 1});
            for (auto &layer : layers) {
                layer.start = trace_forms.size() / 64;
                for (int i = 0; i < 128; ++i) {
                    double a = i * 3.141592653589793 / 64;
                    Int x = Int(200 * layer.radius * std::cos(a));
                    Int y = Int(200 * layer.radius * std::sin(a));
                    if (squared(x) + squared(y) > squared(200 * layer.radius))
                        throw std::runtime_error("conditional radius exceeded");
                    trace_forms.push_back({{x, y, -100 * (100 + layer.alpha)},
                                           100 * (100 - layer.alpha)});
                }
            }
        }
        for (int i = 0; i < 3; i++)
            for (int j = 0; j <= i; j++)
                visit({i, 0, 0, 0}, {j, 0, 0, 0});
        std::cout << leaves << " " << pure << " " << deepest << std::endl;
    }
};
int main() {
    try {
        Cover().run();
    } catch (const std::exception &err) {
        std::cerr << err.what() << "\n";
        return 1;
    }
}
