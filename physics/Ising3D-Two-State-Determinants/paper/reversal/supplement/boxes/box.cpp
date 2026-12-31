// Even subgraphs of an open L x m x n box. Output [t^(2d)] S for d = 0,...,M/2.
// The recurrence uses arithmetic modulo 2^64. See check.py for reconstruction.
#include <algorithm>
#include <bitset>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <thread>
#include <vector>

using Word = std::uint64_t;
using Mask = std::size_t;
using Offset = std::uint32_t; // word offsets, including a final sentinel
static_assert(sizeof(Mask) >= 8, "The large boxes require a 64-bit build");

int positive(const char* arg) {
    int value;
    const auto end = arg + std::strlen(arg);
    const auto parsed = std::from_chars(arg, end, value);
    if (parsed.ec != std::errc() || parsed.ptr != end || value <= 0)
        throw std::invalid_argument("expected a positive integer");
    return value;
}

int count(Mask mask) {
    return static_cast<int>(std::bitset<32>(mask).count()); // at most 30 sites
}

int main(int argc, char** argv) try {
    if (argc != 6) throw std::invalid_argument("usage: box L m n M jobs");
    const int L = positive(argv[1]), m = positive(argv[2]), n = positive(argv[3]);
    const int M = positive(argv[4]), jobs = positive(argv[5]);
    if (M > 28 || M % 2 || L > 15 || L < m || m < n || L + m + n > M / 2 + 3)
        throw std::invalid_argument("box or order outside the proved range");

    const int sites = m * n, width = M / 2 + 1;
    const Mask states = Mask{1} << (sites - 1);
    // The defect set has even size. Reconstruct its last bit by parity.
    auto full = [=](Mask x) { return x | ((count(x) & 1) ? states : 0); };
    Mask black = 0;
    std::vector<Mask> edges;
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) {
            const Mask bit = Mask{1} << (i * n + j);
            if ((i + j) % 2 == 0) black |= bit;
            if (i + 1 < m) edges.push_back(bit | (bit << n));
            if (j + 1 < n) edges.push_back(bit | (bit << 1));
        }
    }

    // For b black and w white defects, both the processed edges and any
    // completion need at least h=max(b,w) edges, with parity b == w (mod 2).
    // Store only h,h+2,...,M-h. Swapping colors at the next layer leaves
    // this interval unchanged.
    std::vector<Offset> start(states + 1);
    std::size_t words = 0;
    for (Mask x = 0; x < states; ++x) {
        const Mask defects = full(x);
        const int h = std::max(count(defects & black), count(defects & ~black));
        words += std::max(0, width - h);
        if (words > std::numeric_limits<Offset>::max())
            throw std::overflow_error("packed transfer offset exceeds 32 bits");
        start[x + 1] = static_cast<Offset>(words);
    }
    std::vector<Word> v(words);
    v[0] = 1;

    // Each pass has independent updates. Run small boxes serially.
    auto pass = [=](auto update) {
        const Mask workers = std::min<Mask>(jobs, 1 + states / 32768);
        auto run = [&](Mask i) {
            const Mask end = (i + 1) * states / workers;
            for (Mask x = i * states / workers; x < end; ++x) update(x);
        };
        std::vector<std::thread> pool;
        try {
            for (Mask i = 1; i < workers; ++i) pool.emplace_back(run, i);
        } catch (...) {
            for (auto& worker : pool) worker.join();
            throw;
        }
        run(0);
        for (auto& worker : pool) worker.join();
    };

    for (int layer = 0; layer < L; ++layer) {
        if (layer > 0) {
            // The vertical edges are forced at exactly the odd-degree sites.
            pass([&](Mask x) {
                const int shift = count(full(x)) / 2;
                if (!shift) return;
                Word* p = v.data() + start[x];
                const int size = static_cast<int>(start[x + 1] - start[x]);
                for (int d = size - 1; d >= 0; --d)
                    p[d] = d >= shift ? p[d - shift] : 0;
            });
        }
        for (Mask edge : edges) {
            const Mask toggle = edge & (states - 1);
            const Mask low = toggle & -toggle;
            pass([&](Mask x) {
                if (x & low) return; // process each pair once
                const Mask y = x ^ toggle;
                Word* p = v.data() + start[x];
                Word* q = v.data() + start[y];
                const int nx = static_cast<int>(start[x + 1] - start[x]);
                const int ny = static_cast<int>(start[y + 1] - start[y]);
                // Toggling one site of each color changes h by exactly one.
                // The longer row p starts one degree before q. Inserting
                // the edge sends p[d] to q[d] and q[d] to p[d+1].
                if (nx < ny) std::swap(p, q);
                for (int d = std::min(nx, ny) - 1; d >= 0; --d) {
                    p[d + 1] += q[d]; // read q before updating it
                    q[d] += p[d];
                }
            });
        }
    }
    // Only the empty defect set can terminate at the open boundary.
    for (int d = 0; d < width; ++d) std::cout << v[d] << '\n';
    return 0;
} catch (const std::exception& e) {
    std::cerr << "box: " << e.what() << '\n';
    return 1;
}
