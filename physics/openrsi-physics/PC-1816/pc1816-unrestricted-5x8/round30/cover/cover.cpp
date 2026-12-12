// Closed cube-face cover of two old qubit axes and a pure fifth Bloch vector.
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

Int read_int(Int lo, Int hi) {
    Int x;
    if (!(std::cin >> x) || x < lo || x > hi)
        throw std::runtime_error("invalid table input");
    return x;
}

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
    Int norm2_lower = 0;
    for (int k = 0; k < 3; ++k) {
        Int lo = points[0][k], hi = lo;
        for (const auto &p : points) {
            lo = std::min(lo, p[k]);
            hi = std::max(hi, p[k]);
        }
        Int nearest = std::max({Int(0), lo, -hi});
        norm2_lower += nearest * nearest;
    }
    for (const auto &p : points) {
        Int value = dot(a, p);
        if (value < 0 && squared(value) >= squared(c) * norm2_lower)
            return false;
    }
    return true;
}

struct TraceForm {
    Vector n;
    Int t;
};
struct Support {
    bool available = false;
    Int constant = 0;
    Vector v{};
};
struct Level {
    bool trace = false;
    Support support;
    std::vector<Bits> caps;
};
struct Direction {
    Vector n;
    std::vector<Level> levels;
};
struct SphereFace {
    Patch patch;
    int sign;
    Corners corners;
};

class Cover {
    int k, units, fifth_side, max_depth;
    std::vector<Vector> duals;
    std::vector<TraceForm> trace_forms;
    std::vector<Direction> directions;
    std::vector<SphereFace> sphere;
    std::map<Patch, Bits> trace_cache;
    std::map<Patch, std::vector<int>> level_cache;
    std::size_t words = 0;
    unsigned long long leaves = 0, fifth_leaves = 0;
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

    const std::vector<int> &levels(Patch p) {
        auto [it, fresh] = level_cache.try_emplace(p);
        auto &result = it->second;
        if (!fresh)
            return result;
        auto ps = corners(p);
        for (const auto &dir : directions) {
            // Four same-sign inequalities propagate by convexity of the norm.
            int lo = 0, hi = static_cast<int>(dir.levels.size());
            const int sign = dot(dir.n, ps[0]) >= 0 ? 1 : -1;
            while (hi - lo > 1) {
                int mid = (lo + hi) / 2;
                bool admissible = true;
                for (const auto &point : ps) {
                    Int d = sign * dot(dir.n, point) * units;
                    if (d <= 0 || squared(d) < squared(mid) * dot(point, point)) {
                        admissible = false;
                        break;
                    }
                }
                if (admissible)
                    lo = mid;
                else
                    hi = mid;
            }
            result.push_back(lo);
        }
        return result;
    }

    bool on_patch(const std::vector<const Level *> &chosen, const Vector &q, Patch p, int sign,
                  int remaining) const {
        auto ps = corners(p, sign);
        // The fifth population ratio is always nonnegative.
        if (positive({-q[0], -q[1], -q[2]}, -scale / 2, ps))
            return true;
        for (const auto *row : chosen) {
            const auto &s = row->support;
            if (s.available &&
                positive({s.v[0] - q[0], s.v[1] - q[1], s.v[2] - q[2]}, s.constant, ps))
                return true;
        }
        if (!remaining)
            return false;
        auto [f, d, i, j] = p;
        for (int u = 0; u < 2; ++u)
            for (int v = 0; v < 2; ++v) {
                if (!on_patch(chosen, q, {f, d + 1, 2 * i + u, 2 * j + v}, sign, remaining - 1))
                    return false;
            }
        return true;
    }

    bool fifth(const std::vector<const Level *> &chosen) const {
        for (std::size_t q = 0; q < duals.size(); ++q) {
            bool complete = true;
            for (std::size_t word = 0; word < words && complete; ++word) {
                std::uint64_t covered = 0;
                for (const auto *row : chosen) {
                    covered |= row->caps[q][word];
                    if (~covered == 0)
                        break;
                }
                while (auto missing = ~covered) {
                    int bit = __builtin_ctzll(missing);
                    const auto &f = sphere[64 * word + bit];
                    if (!on_patch(chosen, duals[q], f.patch, f.sign, 2)) {
                        complete = false;
                        break;
                    }
                    covered |= std::uint64_t(1) << bit;
                }
            }
            if (complete)
                return true;
        }
        return false;
    }

    // These normals are suggested in floating point. Every use below checks
    // the resulting integer normal, threshold and halfspace on closed cells.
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

    // At scale 2^16 enclose d=(4 beta,0,2(1-beta²))/(1+beta²).
    static constexpr Int E = 65536;
    Vector dlo{}, dhi{};
    void marginal_range(Int l, Int h) {
        constexpr Int R = 10000;
        const Int dl = R * R + l * l, dh = R * R + h * h;
        dlo = {floor_div(4 * E * R * l, dl), 0, floor_div(2 * E * (R * R - h * h), dh)};
        dhi = {ceil_div(4 * E * R * h, dh), 0, ceil_div(2 * E * (R * R - l * l), dl)};
    }
    bool local_form(const Vector &n, Int t, Inequality &row) const {
        Int tl = -16 * t * E, th = tl;
        for (int j = 0; j < 3; ++j) {
            tl += 2 * std::min(n[j] * dlo[j], n[j] * dhi[j]);
            th += 2 * std::max(n[j] * dlo[j], n[j] * dhi[j]);
        }
        const Int det = 300 * (dot(n, n) - t * t);
        if (th >= 0 || det <= 0)
            return false;
        const Wide den = Wide(det) * E * E;
        const auto scalar = [&](Int T) { return 8 * squared(T) + Wide(60) * t * E * T; };
        Wide low = std::min(scalar(tl), scalar(th));
        if (4 * tl <= -15 * t * E && -15 * t * E <= 4 * th)
            low = -225 * squared(t * E) / 2;
        Int c = floor_div(low * scale, den) - scale / 2;
        if (c > 0) {
            row = {c, {0, 0, 0}};
            return true;
        } // averaged trace
        Int rad = 0;
        Vector v{};
        for (int i = 0; i < 3; ++i) {
            Wide a = Wide(60) * n[i] * tl * E * E, b = Wide(60) * n[i] * th * E * E;
            Int l = floor_div((std::min(a, b) + squared(th) * dlo[i]) * scale, den * E);
            Int h = ceil_div((std::max(a, b) + squared(tl) * dhi[i]) * scale, den * E);
            if (l < -100000000 || h > 100000000)
                return false;
            v[i] = (l + h) / 2;
            // Triangle inequality for errors of the three coefficients.
            rad += std::max(v[i] - l, h - v[i]);
        }
        row = {c - rad, v};
        return true;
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

    // Approximate cyclic projections find a candidate dual. Only the exact
    // patch test may certify it. Each cut is evaluated on a unit Bloch vector.
    static Vector fit(const std::vector<Inequality> &rows, const std::vector<Real> &cuts) {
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
        Real best{}, q{.25 * scale, 0, -.5 * scale};
        double bestgap = -1e99;
        for (int it = 0; it < 110; it++) {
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
            if (worst > bestgap) {
                best = q;
                bestgap = worst;
            }
            for (int k = 0; k < 3; k++)
                q[k] -= samples[j][k] * (.27 * scale / (1 + it * .16));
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
    bool adaptive(Patch a, Patch b, const std::vector<const Level *> &chosen) const {
        if (a[1] + b[1] < 5)
            return false;
        std::vector<Inequality> rows{{-scale / 2, {0, 0, 0}}};
        auto ca = corners(a), cb = corners(b);
        for (auto n : suggested(a, b)) {
            auto t = threshold(n, ca, cb);
            Inequality row;
            if (!local_form(n, t, row))
                continue;
            if (row.first > 0)
                return true;
            rows.push_back(row);
        }
        for (auto *level : chosen)
            if (level->support.available)
                rows.push_back({level->support.constant, level->support.v});
        std::vector<Real> cuts;
        // Try the most relevant supports first. Ordering has no effect on validity.
        std::sort(rows.begin(), rows.end(),
                  [](const auto &a, const auto &b) { return a.first > b.first; });
        for (int attempt = 0; attempt < (a[1] + b[1] >= 10 ? 5 : 1); attempt++) {
            auto q = fit(rows, cuts);
            bool closed = true;
            for (int face = 0; face < 3; face++)
                for (int sign : {-1, 1}) {
                    Real miss{};
                    if (!certify_fifth(rows, q, {face, 0, 0, 0}, sign, 8, miss)) {
                        cuts.push_back(miss);
                        closed = false;
                    }
                }
            if (closed)
                return true;
        }
        return false;
    }

    void visit(Patch a, Patch b) {
        const auto &x = trace_mask(a);
        const auto &y = trace_mask(b);
        for (std::size_t j = 0; j < x.size(); ++j) {
            if (x[j] & y[j]) {
                ++leaves;
                return;
            }
        }
        const auto &left = levels(a);
        const auto &right = levels(b);
        std::vector<const Level *> chosen;
        chosen.reserve(directions.size());
        for (std::size_t i = 0; i < directions.size(); ++i) {
            const auto &row = directions[i].levels[std::min(left[i], right[i])];
            if (row.trace) {
                ++leaves;
                return;
            }
            chosen.push_back(&row);
        }
        if (fifth(chosen) || adaptive(a, b, chosen)) {
            ++leaves;
            ++fifth_leaves;
            return;
        }
        if (a[1] > b[1])
            std::swap(a, b);
        auto [f, d, i, j] = a;
        if (d >= max_depth) {
            for (auto p : {a, b})
                for (int idx : p)
                    std::cerr << idx << ' ';
            throw std::runtime_error("uncovered old patch pair");
        }
        deepest = std::max(deepest, d + 1 + b[1]);
        for (int u = 0; u < 2; ++u)
            for (int v = 0; v < 2; ++v)
                visit(b, {f, d + 1, 2 * i + u, 2 * j + v});
    }

  public:
    void run() {
        k = read_int(1, 32);
        units = read_int(1, 256);
        fifth_side = read_int(8, 32);
        max_depth = read_int(1, 14);
        auto low = read_int(0, 10000);
        auto high = read_int(low, 10000);
        marginal_range(low, high);
        if (fifth_side & (fifth_side - 1))
            throw std::runtime_error("fifth side must be dyadic");
        auto nstat = read_int(0, 30000);
        for (int i = 0; i < nstat; ++i) {
            TraceForm h;
            for (auto &v : h.n)
                v = read_int(-2000000, 2000000);
            h.t = read_int(0, h.n[2]);
            trace_forms.push_back(h);
        }
        auto ndual = read_int(1, 256);
        for (int i = 0; i < ndual; ++i) {
            Vector q{};
            for (auto &v : q)
                v = read_int(-1000000, 1000000);
            duals.push_back(q);
        }
        int df = 0;
        while ((1 << df) < fifth_side)
            ++df;
        for (int f = 0; f < 3; ++f)
            for (int sign : {-1, 1})
                for (int i = 0; i < fifth_side; ++i)
                    for (int j = 0; j < fifth_side; ++j) {
                        Patch p{f, df, i, j};
                        sphere.push_back({p, sign, corners(p, sign)});
                    }
        words = sphere.size() / 64;
        for (int x = -k; x <= k; ++x)
            for (int y = -k; y <= k; ++y)
                for (int z = 0; z <= k; ++z) {
                    if (std::max({std::abs(x), std::abs(y), z}) != k)
                        continue;
                    Direction dir{{x, y, z}, {}};
                    for (int t = 0; t <= units * z; ++t) {
                        int flag = read_int(-1, 1);
                        Support s;
                        s.available = flag == 0;
                        s.constant = read_int(-1000000000, 1000000000);
                        for (auto &a : s.v)
                            a = read_int(-1000000000, 1000000000);
                        Level row;
                        row.support = s;
                        row.trace = flag == 1 || (!dir.levels.empty() && dir.levels.back().trace);
                        if (!row.trace) {
                            if (dir.levels.empty())
                                row.caps.assign(duals.size(), Bits(words));
                            else
                                row.caps = dir.levels.back().caps;
                            if (s.available)
                                for (std::size_t q = 0; q < duals.size(); ++q) {
                                    Vector v{s.v[0] - duals[q][0], s.v[1] - duals[q][1],
                                             s.v[2] - duals[q][2]};
                                    for (std::size_t j = 0; j < sphere.size(); ++j) {
                                        auto bit = std::uint64_t(1) << (j % 64);
                                        if (!(row.caps[q][j / 64] & bit) &&
                                            positive(v, s.constant, sphere[j].corners))
                                            row.caps[q][j / 64] |= bit;
                                    }
                                }
                        }
                        dir.levels.push_back(std::move(row));
                    }
                    directions.push_back(std::move(dir));
                }
        std::string extra;
        if (std::cin >> extra)
            throw std::runtime_error("extra table input");
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j <= i; ++j)
                visit({i, 0, 0, 0}, {j, 0, 0, 0});
        std::cout << "PASS " << leaves << " closed old-axis pairs, " << fifth_leaves
                  << " by the fifth-ray test, max combined depth " << deepest << '\n';
    }
};

int main() {
    try {
        Cover().run();
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
