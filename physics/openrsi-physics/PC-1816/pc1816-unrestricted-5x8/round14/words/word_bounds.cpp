// All-state single-word tests on the two half-angle sheets. Discovery supplies
// only integer Hermitian directions. This program proves every reported box.
#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <mutex>
#include <set>
#include <stdexcept>
#include <thread>
#include <vector>
using I = std::int64_t;
using Wide = __int128;
using Index = std::array<int, 4>;
using Coeff = std::array<I, 9>;
using Vec = std::array<I, 3>;
constexpr I S = I(1) << 24;

I floorq(I x, I y) { return x / y - (x % y < 0); }
I ceilq(I x, I y) { return -floorq(-x, y); }
I isqrt(I x) {
    if (x < 0)
        throw std::runtime_error("negative root");
    I a = std::sqrt(static_cast<double>(x));
    while ((a + 1) * (a + 1) <= x)
        ++a;
    while (a * a > x)
        --a;
    return a;
}
struct Interval {
    I l, h;
};
Interval constant(I a) { return {S * a, S * a}; }
Interval frac(I a, I b) { return {floorq(a * S, b), ceilq(a * S, b)}; }
Interval operator+(Interval a, Interval b) { return {a.l + b.l, a.h + b.h}; }
Interval operator-(Interval a) { return {-a.h, -a.l}; }
Interval operator-(Interval a, Interval b) { return a + -b; }
Interval operator*(Interval a, Interval b) {
    auto mm = std::minmax({a.l * b.l, a.l * b.h, a.h * b.l, a.h * b.h});
    return {floorq(mm.first, S), ceilq(mm.second, S)};
}
Interval root(Interval a) { return {isqrt(a.l * S), isqrt(a.h * S) + 1}; }
struct Complex {
    Interval r, i;
};
Complex real(Interval a) { return {a, constant(0)}; }
Complex operator+(Complex a, Complex b) { return {a.r + b.r, a.i + b.i}; }
Complex operator*(Complex a, Complex b) { return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r}; }
Complex conj(Complex a) { return {a.r, -a.i}; }

struct Projector {
    Coeff m;
    I error;
};
struct Corner {
    std::array<Projector, 15> ray;
};
struct Cell {
    int sign, depth;
    Index p;
};
const Index numerator = {5, 1, 5, 1}, denominator = {12, 3, 12, 1};
int level(int d, int axis) { return (d + 3 - axis) / 4; }

Corner geometry(int sign, const Index &pos, int N) {
    // t = width*pos/N. Sin and cosine follow by exact rational evaluation.
    std::array<Interval, 4> c, s;
    for (int a = 0; a < 4; ++a) {
        I t = numerator[a] * pos[a], d = I(denominator[a]) * N;
        c[a] = frac(d * d - t * t, d * d + t * t);
        s[a] = frac(2 * t * d, d * d + t * t);
    }
    Complex phase = {sign == 1 ? c[3] : -c[3], s[3]};
    auto mix = [&](Interval x, Interval y) { return real(x) * phase + real(y); };
    Complex U[3][3] = {{mix(-c[2] * s[0], -s[2] * s[1] * c[0]),
                        mix(c[2] * c[0], -s[2] * s[1] * s[0]), real(s[2] * c[1])},
                       {real(c[1] * c[0]), real(c[1] * s[0]), real(s[1])},
                       {mix(s[2] * s[0], -c[2] * s[1] * c[0]),
                        mix(-s[2] * c[0], -c[2] * s[1] * s[0]), real(c[2] * c[1])}};
    static const auto z = []() {
        std::array<Complex, 5> z;
        Interval c = (root(constant(5)) - constant(1)) * frac(1, 4);
        Complex gen = {c, root(constant(1) - c * c)};
        z[0] = real(constant(1));
        for (int k = 1; k < 5; ++k)
            z[k] = z[k - 1] * gen;
        return z;
    }();
    Corner result;
    for (int j = 0; j < 3; ++j) {
        for (int k = 0; k < 5; ++k) {
            std::array<Interval, 9> list;
            for (int i = 0; i < 3; ++i)
                list[i] = (U[i][j] * conj(U[i][j])).r;
            int next = 3;
            for (int i = 0; i < 3; ++i)
                for (int l = i + 1; l < 3; ++l) {
                    auto x = U[i][j] * conj(U[l][j]) * z[(5 + k * (i - l) % 5) % 5];
                    list[next++] = x.r;
                    list[next++] = x.i;
                }
            auto &p = result.ray[3 * k + j];
            p.error = 0;
            for (int i = 0; i < 9; ++i) {
                auto a = list[i];
                p.m[i] = floorq(a.l + a.h, 2);
                p.error = std::max(p.error, a.h - p.m[i]);
                if (std::abs(p.m[i]) > S + 1024 || p.error > 1024)
                    throw std::runtime_error("projector bounds");
            }
        }
    }
    return result;
}
using Gaussian = std::array<I, 2>;
Gaussian times(Gaussian a, Gaussian b) {
    return {a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]};
}
struct Direction {
    Coeff h, adj;
    I trace, norm_h, norm_adj, frob;
    explicit Direction(Coeff entries) : h(entries) {
        Gaussian H[3][3]{};
        int n = 3;
        for (int i = 0; i < 3; ++i) {
            H[i][i] = {h[i], 0};
            for (int j = i + 1; j < 3; ++j) {
                H[i][j] = {h[n], h[n + 1]};
                H[j][i] = {h[n], -h[n + 1]};
                n += 2;
            }
        }
        n = 3;
        for (int i = 0; i < 3; ++i)
            for (int j = i; j < 3; ++j) {
                int r[2], v[2], u = 0, w = 0;
                for (int k = 0; k < 3; ++k) {
                    if (k != j)
                        r[u++] = k;
                    if (k != i)
                        v[w++] = k;
                }
                auto x = times(H[r[0]][v[0]], H[r[1]][v[1]]);
                auto y = times(H[r[0]][v[1]], H[r[1]][v[0]]);
                int parity = (i + j) % 2 ? -1 : 1;
                if (i == j)
                    adj[i] = parity * (x[0] - y[0]);
                else {
                    adj[n++] = parity * (x[0] - y[0]);
                    adj[n++] = parity * (x[1] - y[1]);
                }
            }
        trace = h[0] + h[1] + h[2];
        norm_h = norm_adj = 0;
        I f = 0;
        for (int i = 0; i < 9; ++i) {
            if (std::abs(h[i]) > 30000)
                throw std::runtime_error("direction too large");
            auto factor = i < 3 ? 1 : 2;
            f += factor * h[i] * h[i];
            h[i] *= factor;
            adj[i] *= factor;
            norm_h += std::abs(h[i]);
            norm_adj += std::abs(adj[i]);
        }
        frob = isqrt(f) + 1;
    }
    I lower(const Projector &r) const {
        I m = 0, d = 0;
        for (int i = 0; i < 9; ++i) {
            m += h[i] * r.m[i];
            d += adj[i] * r.m[i];
        }
        // The two eigenvalues of the compression to r-perp have trace
        // tr(H)-r*Hr and determinant r*adj(H)r. Bound their smaller root.
        I tl = trace - ceilq(m + norm_h * r.error, S);
        I th = trace - floorq(m - norm_h * r.error, S);
        I dl = floorq(d - norm_adj * r.error, S);
        I delta = std::max<I>(0, std::max(tl * tl, th * th) - 4 * dl);
        return floorq(tl - isqrt(delta) - 1, 2);
    }
    I axis_lower() const {
        I v = -999999;
        for (int i = 0; i < 3; ++i) {
            Projector p{};
            p.m[i] = S;
            v = std::max(v, lower(p));
        }
        return v;
    }
};
Wide dot(Vec a, Vec b) { return Wide(a[0]) * b[0] + Wide(a[1]) * b[1] + Wide(a[2]) * b[2]; }
Vec cross(Vec a, Vec b) {
    return {a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]};
}
struct Polygon {
    // Positive homogeneous vertex and the supporting plane of its outgoing edge.
    struct Vertex {
        Vec v, edge;
    };
    std::vector<Vertex> a, b;
    Polygon() : a{{{1, 0, 0}, {0, 0, 1}}, {{0, 1, 0}, {1, 0, 0}}, {{0, 0, 1}, {0, 1, 0}}} {}
    bool add(Vec row) {
        b.clear();
        for (size_t i = 0; i < a.size(); ++i) {
            const auto &u = a[i];
            const auto &v = a[(i + 1) % a.size()];
            bool au = dot(u.v, row) >= 0, av = dot(v.v, row) >= 0;
            if (au)
                b.push_back(u);
            if (au != av) {
                auto x = cross(row, u.edge);
                if (x[0] + x[1] + x[2] < 0)
                    for (I &e : x)
                        e = -e;
                if (*std::min_element(x.begin(), x.end()) < 0 || !(x[0] + x[1] + x[2]))
                    throw std::runtime_error("invalid polygon intersection");
                b.push_back({x, au ? row : u.edge});
            }
        }
        std::swap(a, b);
        return !a.empty();
    }
};
struct Tile {
    Cell initial;
    std::vector<const Direction *> dirs;
};
using Lower = std::array<I, 15>;
struct Vertex {
    std::vector<Lower> values;
    std::array<Interval, 9> mags;
};
struct Walker {
    Tile &tile;
    int limit, N;
    std::map<Index, Vertex> cache;
    std::vector<Cell> result;
    std::vector<I> axis;
    Walker(Tile &t, int depth) : tile(t), limit(depth), N(1 << level(depth, 0)) {
        for (auto &h : t.dirs)
            axis.push_back(h->axis_lower());
    }
    const Vertex &vertex(Index p) {
        auto it = cache.find(p);
        if (it != cache.end())
            return it->second;
        auto geom = geometry(tile.initial.sign, p, N);
        Vertex v;
        for (int j = 0; j < 3; ++j)
            for (int i = 0; i < 3; ++i) {
                auto q = geom.ray[j];
                v.mags[3 * j + i] = {q.m[i] - q.error, q.m[i] + q.error};
            }
        for (const auto &h : tile.dirs) {
            Lower e;
            for (int j = 0; j < 15; ++j)
                e[j] = h->lower(geom.ray[j]);
            v.values.push_back(e);
        }
        return cache.emplace(p, std::move(v)).first->second;
    }
    bool exclude(const Cell &cell) {
        std::array<const Vertex *, 16> box;
        I width_number = 0;
        for (int j = 0; j < 4; ++j) {
            I step = (12 * numerator[j] / denominator[j]) * (N >> level(cell.depth, j));
            width_number += step * step;
        }
        for (int k = 0; k < 16; ++k) {
            Index p;
            for (int j = 0; j < 4; ++j)
                p[j] = (cell.p[j] + ((k >> j) & 1)) * (N >> level(cell.depth, j));
            box[k] = &vertex(p);
        }
        Polygon polygon;
        for (size_t i = 0; i < tile.dirs.size(); ++i) {
            const auto &h = *tile.dirs[i];
            I err = ceilq(3 * h.frob * width_number, 144 * I(N) * N);
            I target = axis[i]; // coordinate basis is constant on the cell
            Lower minimum = box[0]->values[i];
            for (int k = 1; k < 16; ++k)
                for (int a = 0; a < 15; ++a)
                    minimum[a] = std::min(minimum[a], box[k]->values[i][a]);
            for (int k = 0; k < 5; ++k)
                target = std::min(
                    target,
                    std::max({minimum[3 * k], minimum[3 * k + 1], minimum[3 * k + 2]}) - err);
            Vec test = {h.h[0] - target, h.h[1] - target, h.h[2] - target};
            if (*std::min_element(test.begin(), test.end()) < 0 && !polygon.add(test))
                return true;
        }
        // The nine constant-column words imply |U_ij|sqrt(g_i) <= sum of
        // the two remaining terms. Bound the cross term by a rational tangent.
        I err = ceilq(3 * S * width_number, 144 * I(N) * N);
        const std::array<std::array<I, 2>, 7> ratios = {
            {{1, 1}, {1, 2}, {2, 1}, {1, 4}, {4, 1}, {2, 3}, {3, 2}}};
        for (int j = 0; j < 3; ++j) {
            std::array<Interval, 3> bounds;
            for (int i = 0; i < 3; ++i) {
                Interval a = box[0]->mags[3 * j + i];
                for (int k = 1; k < 16; ++k) {
                    auto q = box[k]->mags[3 * j + i];
                    a.l = std::min(a.l, q.l);
                    a.h = std::max(a.h, q.h);
                }
                bounds[i] = {std::max<I>(0, a.l - err), std::min(S, a.h + err)};
            }
            for (int i = 0; i < 3; ++i) {
                int a = (i + 1) % 3, b = (i + 2) % 3;
                I upper = isqrt(bounds[a].h * bounds[b].h) + 1;
                for (auto t : ratios) {
                    Vec row;
                    row[i] = -bounds[i].l;
                    row[a] = bounds[a].h + ceilq(upper * t[0], t[1]);
                    row[b] = bounds[b].h + ceilq(upper * t[1], t[0]);
                    if (!polygon.add(row))
                        return true;
                }
            }
        }
        return false;
    }
    bool visit(Cell c) {
        if (exclude(c)) {
            result.push_back(c);
            return true;
        }
        if (c.depth >= limit)
            return false;
        size_t start = result.size();
        auto child = c;
        int axis = c.depth % 4;
        ++child.depth;
        child.p[axis] *= 2;
        bool left = visit(child);
        ++child.p[axis];
        bool right = visit(child);
        if (left && right) {
            result.resize(start);
            result.push_back(c);
            return true;
        }
        return false;
    }
};
int main(int argc, char **argv) {
    try {
        if (argc == 2 && std::string(argv[1]) == "--controls") {
            Polygon p;
            if (!p.add({-1, 0, 0}) || !p.add({0, -1, 0}) || p.add({0, 0, -1}))
                throw std::runtime_error("simplex boundary control");
            Polygon q;
            if (!q.add({1, -1, 0}) || !q.add({-1, 1, 0}) || !q.add({0, 1, -1}) ||
                !q.add({0, -1, 1}) || q.add({1, 1, -3}))
                throw std::runtime_error("simplex singleton control");
            Coeff h = {-10, 11, 5, 4, 7, -3, 4, -6, -3};
            Direction d(h);
            for (int sign : {1, -1}) {
                auto g = geometry(sign, {13, 15, 3, 21}, 32);
                for (int j = 0; j < 15; j++) {
                    std::cout << sign << " " << j << " " << d.lower(g.ray[j]) << " "
                              << g.ray[j].error;
                    for (auto x : g.ray[j].m)
                        std::cout << " " << x;
                    std::cout << "\n";
                }
            }
            return 0;
        }
        if (argc != 5)
            throw std::runtime_error("usage: word_bounds directions.txt cells.txt depth workers");
        std::ifstream input(argv[1]);
        std::ofstream output(argv[2]);
        if (!input || !output)
            throw std::runtime_error("input/output path");
        int depth = std::stoi(argv[3]), jobs = std::stoi(argv[4]);
        if (depth < 8 || depth > 28 || jobs < 1 || jobs > 64)
            throw std::runtime_error("depth or worker limit");
        std::vector<Tile> tiles;
        int total, number_tiles;
        std::string magic;
        if (!(input >> magic >> total >> number_tiles) || magic != "H51WORDS1" || total < 1 ||
            total > 2000000 || number_tiles < 1 || number_tiles > 140000)
            throw std::runtime_error("invalid form table");
        std::vector<Direction> normals;
        normals.reserve(total);
        for (int i = 0; i < total; ++i) {
            Coeff h;
            for (I &x : h)
                if (!(input >> x) || x < -30000 || x > 30000)
                    throw std::runtime_error("invalid Hermitian form");
            normals.emplace_back(h);
        }
        int sign, base;
        Index p;
        int count;
        while (input >> sign >> base >> p[0] >> p[1] >> p[2] >> p[3] >> count) {
            if ((sign != 1 && sign != -1) || base % 4 || base < 4 || base > depth || count < 0 ||
                count > 64)
                throw std::runtime_error("invalid tile");
            for (int j = 0; j < 4; ++j)
                if (p[j] < 0 || p[j] >= (1 << (base / 4)))
                    throw std::runtime_error("invalid tile coordinates");
            Tile tile{{sign, base, p}, {}};
            for (int i = 0; i < count; ++i) {
                int id;
                if (!(input >> id) || id < 0 || id >= total)
                    throw std::runtime_error("invalid direction ID");
                tile.dirs.push_back(&normals[id]);
            }
            tiles.push_back(std::move(tile));
        }
        if (!input.eof() || int(tiles.size()) != number_tiles)
            throw std::runtime_error("malformed template");
        std::atomic<size_t> next{0};
        std::vector<std::vector<Cell>> results(tiles.size());
        std::vector<std::thread> threads;
        for (int i = 0; i < jobs; ++i)
            threads.emplace_back([&]() {
                for (;;) {
                    auto id = next++;
                    if (id >= tiles.size())
                        break;
                    if (tiles[id].dirs.empty())
                        continue;
                    Walker w(tiles[id], depth);
                    w.visit(tiles[id].initial);
                    results[id] = std::move(w.result);
                }
            });
        for (auto &th : threads)
            th.join();
        std::uint64_t count_cells = 0, weight = 0;
        for (const auto &part : results)
            for (const auto &c : part) {
                output << c.sign << " " << c.depth;
                for (int n : c.p)
                    output << " " << n;
                output << "\n";
                weight += std::uint64_t(1) << (depth - c.depth);
                ++count_cells;
            }
        std::cout << count_cells << " certified cells, " << weight << " / "
                  << (std::uint64_t(2) << depth) << " full chart.\n";
    } catch (const std::exception &e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
