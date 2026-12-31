// C++17. Generic rank of the direction-dependent family at A=I, C=0.
// Compile with c++ -std=c++17 -O3 rank73.cpp -o rank73 and run ./rank73.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

// -DSEED repeats the interpolation minor check by left multiplication,
// independently of the Python witness which propagates from the other end.
#ifdef SEED
constexpr int stop = 74;
#else
constexpr int stop = 148;
#endif
constexpr int side = stop + 3;
constexpr int volume = side * side * side;
constexpr int origin = volume / 2;
constexpr int step[6] = {1, -1, side, -side, side * side, -side * side};
using Matrix = std::array<std::uint16_t, 12>;
using Row = std::bitset<96>;

// Static zero initialization matters at the expanding frontier. A point of
// norm k+1 first accessed as input at step k has never been written.
static Matrix f[2][volume];
std::array<std::vector<int>, 12> edges;

void initialize() {
    // Each hex character gives the four row-major block entries, low bit first.
    std::string turns = "63cea7c46926aa7437725417";
    int j = 0;
    for (int u = 0; u < 6; ++u) {
        for (int v = 0; v < 6; ++v) {
            int val = (u == v) ? 9 : 0;
            if (u/2 != v/2) {
#ifdef SEED
                val = ((15323437 >> j)&1) + 2*((2752199 >> j)&1) + 8*((11832185 >> j)&1);
                ++j;
#else
                char c = turns.at(j++);
                val = c <= '9' ? c - '0' : c - 'a' + 10;
#endif
            }
            for (int a = 0; a < 2; ++a)
                for (int b = 0; b < 2; ++b)
                    if (val & (1 << (2*a+b)))
                        edges[2*u+a].push_back(2*v+b);
        }
    }
    for (int i = 0; i < 12; ++i)
        f[0][origin][i] = 1 << i;
}

void advance(int k) {
    const int r = std::min(k, stop-k);
    // k and stop-k have the same parity. A surviving walk cannot exceed
    // either Manhattan radius. Each stored row is a bitset of end states.
    for (int x = -r; x <= r; ++x) {
        int m = r - std::abs(x);
        for (int y = -m; y <= m; ++y) {
            int h = m - std::abs(y);
            for (int z = -h; z <= h; z += 2) {
                int i = origin + x + y*side + z*side*side;
                Matrix &next = f[k%2][i];
                for (int a = 0; a < 12; ++a) {
                    const Matrix &prev = f[(k-1)%2][i-step[a/2]];
                    std::uint16_t s = 0;
                    for (int b : edges[a])
                        s ^= prev[b];
                    next[a] = s;
                }
            }
        }
    }
}

Row derivative(int k) {
    Row result;
    int j = 0;
    for (int u = 0; u < 6; ++u) {
        const Matrix &p = f[k%2][origin - step[u]];
        for (int v = 0; v < 6; ++v) {
            if (u/2 == v/2)
                continue;
            for (int a = 0; a < 2; ++a)
                for (int b = 0; b < 2; ++b)
                    result[j++] = (p[2*v+b] >> (2*u+a)) & 1;
        }
    }
    return result;
}

int main() {
    initialize();
    std::array<Row, 96> pivots{};
    int rank = 0;
    for (int k = 1; k < stop; ++k) {
        advance(k);
        if (k < 3 || k % 2 == 0)
            continue;
        Row row = derivative(k);
#ifdef SEED
        for (int j=0; j<96; ++j)
            if (j%2 || j/2 == 32 || j/2 > 36) row[j] = false;
#endif
        for (int j = 0; j < 96; ++j) {
            if (!row[j])
                continue;
            if (pivots[j].none()) {
                pivots[j] = row;
                ++rank;
                break;
            }
            row ^= pivots[j];
        }
    }
    std::cout << "Rank " << rank << " over F2 through t^" << stop << '\n';
    if (rank != stop/2-1)
        throw std::runtime_error("rank too low");
}

