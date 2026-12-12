// Test a sequence of incidence patterns for the two active lists.
// A code consists of two or three bits for each useful Bob input.
#include <algorithm>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
int width, rows, cols, triples;
int mask[4], forced[10][4], marks[10], order[10];
int freq[2][12];
bool covers[4096];
std::vector<int> domain[11][10];
long long visited;

void require(bool ok) {
    if (!ok) throw std::runtime_error("invalid pattern");
}

bool allowed(int bits, int side) {
    for (int z=bits; z; z&=z-1)
        if (freq[side][__builtin_ctz(z)] >= 4) return false;
    return true;
}

void update(int bits, int side, int amount) {
    for (int z=bits; z; z&=z-1) freq[side][__builtin_ctz(z)] += amount;
}

bool search(int depth) {
    ++visited;
    if (depth == rows+cols) return true;
    int i = order[depth], side = (i >= rows);
    for (int a : domain[depth][i]) {
        if (!allowed(a,side)) continue;
        update(a,side,1);
        bool ok = true;
        for (int t=depth+1; t<rows+cols && ok; ++t) {
            int j = order[t];
            auto& dest = domain[depth+1][j];
            dest.clear();
            bool opposite = (j>=rows) != side;
            for (int b : domain[depth][j]) {
                if (__builtin_popcount(a&b) > 1) continue;
                if (opposite && !covers[a|b]) continue;
                // Unmarked items within one list are interchangeable.
                // Equality is intentional, so singleton codes may repeat.
                if (!opposite && !marks[i] && !marks[j] && b<a) continue;
                dest.push_back(b);
            }
            if (dest.empty()) ok = false;
        }
        if (ok && search(depth+1)) return true;
        update(a,side,-1);
    }
    return false;
}

bool possible() {
    require(1<=width && width<=4 && 0<=triples && triples<=width);
    require(rows>0 && cols>0 && rows+cols<=10);
    int bits=0;
    for (int i=0; i<rows+cols; ++i) {
        marks[i]=0;
        order[i]=i;
        for (int t=0; t<width; ++t) forced[i][t]=0;
    }
    for (int t=0; t<width; ++t) {
        mask[t]=(t<triples ? 7 : 3)<<bits;
        if (t<triples) {
            for (int u=0; u<3; ++u) {
                int i;
                require(bool(std::cin>>i) && 0<=i && i<rows+cols);
                require(forced[i][t]==0);
                ++marks[i];
                forced[i][t]=mask[t]^(1<<(bits+u));
            }
        }
        bits += (t<triples ? 3 : 2);
    }
    for (int a=0; a<(1<<bits); ++a) {
        covers[a]=false;
        for (int t=0; t<width; ++t)
            if ((mask[t]&a)==mask[t]) covers[a]=true;
    }

    for (int i=0; i<rows+cols; ++i) {
        auto& v=domain[0][i];
        v={0};
        for (int t=0; t<width; ++t) {
            if (forced[i][t]) {
                for (int& a : v) a |= forced[i][t];
            } else {
                // Keep the option of hitting nothing at this input.
                int n=int(v.size());
                for (int z=mask[t]; z; z&=z-1)
                    for (int j=0; j<n; ++j) v.push_back(v[j] | (z&-z));
            }
        }
        if (v.front()==0) v.erase(v.begin());
    }
    auto cost=[](int i) { return -100*marks[i]+2*(i<rows ? i : i-rows)+(i>=rows); };
    std::sort(order, order+rows+cols, [&](int i, int j) {return cost(i)<cost(j);});
    return search(0);
}
}

int main() {
    int count=0;
    while (std::cin>>width>>rows>>cols>>triples) {
        ++count;
        if (possible()) {
            std::cout<<"feasible "<<count<<" "<<visited<<"\n";
            return 0;
        }
    }
    if (!std::cin.eof()) return 1;
    std::cout<<"excluded "<<count<<" "<<visited<<"\n";
}
