// Exact maximum clique of a simple graph. Input: one 92-byte little-endian
// bitset per vertex for 729 vertices. The binary format omits diagonal edges.
#include <algorithm>
#include <array>
#include <climits>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

constexpr int n = 729;
constexpr int blocks = (n + 63) / 64;
using Bits = std::array<std::uint64_t, blocks>;
using Graph = std::array<Bits, n>;

bool has(const Bits& set, int v) { return (set[v / 64] >> (v % 64)) & 1; }
void add(Bits& set, int v) { set[v / 64] |= std::uint64_t(1) << (v % 64); }
void remove(Bits& set, int v) { set[v / 64] &= ~(std::uint64_t(1) << (v % 64)); }
int size(const Bits& set) {
    int count = 0;
    for (auto block : set) count += __builtin_popcountll(block);
    return count;
}
Graph read_graph(const char* path) {
    std::ifstream f(path, std::ios::binary);
    if (!f) throw std::runtime_error("cannot open input graph");
    Graph graph{};
    for (int i = 0; i < n; ++i) {
        for (int offset = 0; offset < n; offset += 8) {
            int c = f.get();
            if (c == EOF) throw std::runtime_error("short graph");
            for (int bit = 0; bit < 8; ++bit) {
                if ((c >> bit) & 1) {
                    if (offset + bit >= n || offset + bit == i)
                        throw std::runtime_error("unexpected diagonal or padding bit");
                    add(graph[i], offset + bit);
                }
            }
        }
    }
    if (f.get() != EOF) throw std::runtime_error("trailing graph data");
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < i; ++j)
            if (has(graph[i],j) != has(graph[j],i))
                throw std::runtime_error("asymmetric graph");
    return graph;
}

struct Search {
    Graph adj{};
    std::vector<int> perm, current, best;
    std::uint64_t nodes = 0;
    int target = n + 1;
    explicit Search(const Graph& graph) : perm(n) {
        std::iota(perm.begin(), perm.end(), 0);
        std::stable_sort(perm.begin(), perm.end(), [&](int a, int b) {
            return size(graph[a]) > size(graph[b]);
        });
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                if (has(graph[perm[i]],perm[j])) add(adj[i], j);
    }
    void expand(Bits candidates) {
        ++nodes;
        if (current.size() > best.size()) best = current;
        if (static_cast<int>(best.size()) >= target) return;
        std::vector<std::pair<int,int>> colored;
        Bits uncolored = candidates;
        int color = 0;
        while (size(uncolored)) {
            ++color;
            Bits available = uncolored;
            for (int k = 0; k < blocks; ++k) {
                while (available[k]) {
                    int v = 64*k + __builtin_ctzll(available[k]);
                    colored.emplace_back(v, color);
                    remove(uncolored,v); remove(available,v);
                    for (int q = k; q < blocks; ++q) available[q] &= ~adj[v][q];
                }
            }
        }
        for (auto it = colored.rbegin(); it != colored.rend(); ++it) {
            const auto [v,bound] = *it;
            if (current.size()+bound <= best.size()) break;
            Bits next{};
            for (int k=0; k<blocks; ++k) next[k]=candidates[k] & adj[v][k];
            current.push_back(v);
            expand(next);
            current.pop_back();
            if (static_cast<int>(best.size()) >= target) return;
            remove(candidates,v);
        }
    }
};
int main(int argc,char** argv) {
    try {
        if (argc!=2 && argc!=3) throw std::runtime_error("usage: maximum_clique input.bin [target]");
        Search search(read_graph(argv[1]));
        if (argc==3) {
            std::size_t used;
            std::string argument(argv[2]);
            search.target=std::stoi(argument,&used);
            if (used!=argument.size() || search.target<1 || search.target>n)
                throw std::runtime_error("target must lie between 1 and 729");
        }
        Bits all{};
        for (int i=0;i<n;++i) add(all,i);
        search.expand(all);
        std::cout << "{\"omega\":" << search.best.size() << ",\"nodes\":" << search.nodes << ",\"clique\":[";
        for (size_t k=0;k<search.best.size();++k)
            std::cout << (k==0?"":",") << search.perm[search.best[k]];
        std::cout << "]";
        if (argc==3) std::cout << ",\"target_reached\":" << (static_cast<int>(search.best.size()) >= search.target ? "true" : "false");
        std::cout << "}\n";
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n'; return 1;
    }
}
