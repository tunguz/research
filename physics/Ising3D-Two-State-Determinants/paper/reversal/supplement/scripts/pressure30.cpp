// Independent low-order computation of the one extra pressure input mod 3.
// c++ -std=c++17 -O3 -ftrapv pressure30.cpp -o pressure30
// ./pressure30
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using Point = std::array<int, 3>;
using Poly = std::array<std::int64_t, 11>;

struct Edge {
    int i, j;
    bool removed = false;
};

class Box {
    std::vector<Edge> edges;
    std::vector<std::vector<int>> adjacent;
    std::vector<std::vector<int>> distance;

    static Point rotate(Point p) { return {p[1], p[2], p[0]}; }

    // R_ab = polynomial for boundary {a,b} divided by even polynomial.
    // Both endpoints equal means empty boundary. For e = az the recurrence is
    // R_ab(G) = (R_ab(G-e) + t R_zb(G-e)) / (1 + t R_az(G-e)).
    // The full graph distance is a lower bound throughout edge deletion.
    // The graph is bipartite, so only powers of the same parity occur.
    Poly correlation(int a, int b, int k) {
        Poly result{};
        if (a == b) {
            result[0] = 1;
            return result;
        }
        int d = distance[a][b];
        if (d > k) return result;
        for (int e : adjacent[a]) {
            auto &edge = edges[e];
            if (edge.removed) continue;
            int z = edge.i + edge.j - a;
            edge.removed = true;
            result = correlation(a, b, k);
            if (distance[z][b] < k) {
                Poly add = correlation(z, b, k - 1);
                for (int j = d; j <= k; j += 2) result[j] += add[j - 1];
            }
            int start = d;
            while (start <= k && !result[start]) start += 2;
            if (k >= start + 2) {
                Poly den = correlation(a, z, k - start - 1);
                for (int j = start + 2; j <= k; j += 2)
                    for (int r = 2; r <= j - start; r += 2)
                        result[j] -= result[j - r] * den[r - 1];
            }
            edge.removed = false;
            break;
        }
        return result;
    }

public:
    Box(int l, int m, int n, bool cyclic) {
        if (cyclic && (l != m || l != n)) throw std::invalid_argument("quotient requires a cube");
        auto rep = [cyclic](Point p) {
            return cyclic ? std::min({p, rotate(p), rotate(rotate(p))}) : p;
        };
        std::vector<Point> vertices, reps;
        for (int i = 0; i < l; ++i)
            for (int j = 0; j < m; ++j)
                for (int k = 0; k < n; ++k) {
                    Point p{i, j, k};
                    vertices.push_back(p);
                    if (rep(p) == p) reps.push_back(p);
                }
        int v = int(reps.size());
        adjacent.resize(v);
        auto index = [&](Point p) {
            return int(std::lower_bound(reps.begin(), reps.end(), rep(p)) - reps.begin());
        };
        // A cyclic edge orbit contains exactly one edge in direction 0.
        // Parallel edges in the quotient must be retained separately.
        for (Point p : vertices)
            for (int axis = 0; axis < (cyclic ? 1 : 3); ++axis) {
                Point q = p;
                ++q[axis];
                if (q[0] >= l || q[1] >= m || q[2] >= n) continue;
                int a = index(p), b = index(q), e = int(edges.size());
                if (a == b || a >= v || b >= v) throw std::runtime_error("invalid edge");
                adjacent[a].push_back(e);
                adjacent[b].push_back(e);
                edges.push_back({a, b});
            }
        distance.assign(v, std::vector<int>(v, l + m + n));
        for (int i = 0; i < v; ++i)
            for (int j = 0; j < v; ++j) {
                Point a = reps[i], b = reps[j];
                for (int k = 0; k < (cyclic ? 3 : 1); ++k) {
                    int d = std::abs(a[0] - b[0]) + std::abs(a[1] - b[1]) + std::abs(a[2] - b[2]);
                    distance[i][j] = std::min(distance[i][j], d);
                    b = rotate(b);
                }
            }
    }

    // Return tE'/E by summing t R_ab(G-ab) / (1+t R_ab(G-ab)) over edges ab.
    Poly derivative() {
        Poly sums{};
        for (auto &edge : edges) {
            edge.removed = true;
            Poly fg = correlation(edge.i, edge.j, 9);
            edge.removed = false;
            Poly out{};
            for (int j = 2; j <= 10; j += 2) {
                out[j] = fg[j - 1];
                for (int i = 2; i < j; i += 2) out[j] -= out[j - i] * fg[i - 1];
                sums[j] += out[j];
            }
        }
        return sums;
    }
};

void check(int n, const Poly &expected) {
    Poly a = Box(n, n, n, true).derivative();
    Poly b = Box(n - 1, n - 1, n - 1, true).derivative();
    Poly c = Box(n, n - 1, n - 1, false).derivative();
    Poly d = Box(n, n, n - 1, false).derivative();
    std::cout << "n = " << n << " (X H'/H)";
    for (int j = 2; j <= 10; j += 2) {
        auto v = a[j] - b[j] + c[j] - d[j];
        if (v != expected[j]) throw std::runtime_error("unexpected coefficient");
        std::cout << ' ' << v;
    }
    std::cout << '\n';
}

int main() {
    // The four size-3 values can also be computed by binary cycle-space enumeration.
    check(3, {0, 0, 2, 0, 26, 0, -130, 0, -1926, 0, -6758});
    check(17, {0, 0, 2, 0, 26, 0, 374, 0, 6282, 0, 111402});
    std::cout << "z_30 mod 3 = " << 111402 % 3 << '\n';
}
