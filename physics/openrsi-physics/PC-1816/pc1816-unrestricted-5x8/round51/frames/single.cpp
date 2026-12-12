#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using namespace std;
using word = array<int, 6>;
using row = array<int, 7>;
using counts = array<int, 3>;
// One restricted-growth word for each partition into exactly three parts.
// A labels Alice's forbidden answer as a function of the Bob input.
// B labels Bob's forbidden answer as a function of the Alice input.
template <int n> vector<array<int, n>> generate() {
  vector<array<int, n>> ret;
  int limit = 1;
  for (int i = 0; i < n; i++)
    limit *= 3;
  for (int q = 0; q < limit; q++) {
    array<int, n> a;
    int k = q, highest = -1;
    bool sorted = true;
    for (int i = 0; i < n; i++) {
      a[i] = k % 3;
      k /= 3;
      if (a[i] > highest + 1)
        sorted = false;
      highest = max(highest, a[i]);
    }
    if (sorted && highest == 2)
      ret.push_back(a);
  }
  sort(ret.begin(), ret.end());
  return ret;
}
auto A = generate<7>();
auto B = generate<6>();
constexpr int pow3[7] = {1, 3, 9, 27, 81, 243, 729};
vector<vector<int>> iso;
vector<int> category[3], all;
long long levels[7], leaves;
row which;
array<row, 6> picked;
int label[6][7], counting[7][7][8], perm[6], ones[6][7][2];
vector<int> choices[6];
unsigned char hits[7][729][7];
// hits[d][w][j] indexes the answers hit at Bob input j by Alice
// prefix w. Reject if even the sum of individual coverage counts
// falls short of the number of completions of some extended prefix.
bool good(int depth) {
  levels[depth]++;
  if (depth == 6)
    return true;
  for (int i : choices[perm[depth]]) {

    picked[depth] = A[i];
    bool ok = true;
    for (int w = 0; w < pow3[depth] && ok; w++) {
      int cc[3] = {};
      for (int j = 0; j < 7; j++) {
        int p = hits[depth][w][j];
        int q = p | label[depth][j];
        int a = counting[depth + 1][j][p];
        int b = counting[depth + 1][j][q];
        for (int z = 0; z < 3; z++) {
          cc[z] += A[i][j] == z ? b : a;
          hits[depth + 1][w * 3 + z][j] = A[i][j] == z ? q : p;
        }
      }
      if (*min_element(cc, cc + 3) < pow3[5 - depth])
        ok = false;
    }
    if (ok && good(depth + 1))
      return true;
  }
  return false;
}
// Each remaining coordinate has at most one answer hitting its
// assigned Bob label. All other two choices miss that label.
int ways(counts c, int mask) {
  int p = 1;
  for (int i = 0; i < 3; i++)
    p *= pow3[c[i]] - ((mask >> i & 1) ? 0 : 1 << c[i]);
  return p;
}
void leaf() {
  leaves++;
  // Filter each Alice row alone, and branch on smallest lists first.
  for (int x = 0; x < 6; x++) {
    for (int j = 0; j < 7; j++) {
      counts c = {};
      for (int z : B[which[j]])
        c[z]++;
      int v = B[which[j]][x];
      c[v]--;
      ones[x][j][0] = ways(c, 0);
      ones[x][j][1] = ways(c, 1 << v);
    }
    choices[x].clear();
    for (int i = 0; i < int(A.size()); i++) {
      int c[3] = {};
      for (int j = 0; j < 7; j++) {
        int b = ones[x][j][0];
        for (int z = 0; z < 3; z++)
          c[z] += b;
        c[A[i][j]] += ones[x][j][1] - b;
      }
      if (*min_element(c, c + 3) >= 243)
        choices[x].push_back(i);
    }
    if (choices[x].empty())
      return;
  }
  iota(perm, perm + 6, 0);
  sort(perm, perm + 6, [](int a, int b) {
    return choices[a].size() != choices[b].size()
               ? choices[a].size() < choices[b].size()
               : a < b;
  });
  for (int j = 0; j < 7; j++) {
    counts c = {};
    for (int k = 6; k >= 0; k--) {
      for (int m = 0; m < 8; m++)
        counting[k][j][m] = ways(c, m);
      if (k > 0) {
        int z = B[which[j]][perm[k - 1]];
        c[z]++;
        label[k - 1][j] = 1 << z;
      }
    }
  }
  if (good(0)) {
    for (int j : which) {
      for (int z : B[j])
        cout << z;
      cout << " ";
    }
    cout << endl;
    for (int k = 0; k < 6; k++) {
      cout << perm[k] << " ";
      for (int z : picked[k])
        cout << z;
      cout << endl;
    }
    cerr << "Compatible cover found" << endl;
    exit(1);
  }
}
// Sort the Bob columns in each category. Test the current category's
// prefixes under permutations of the six Alice inputs that stabilize
// every completed category as a multiset. The smallest full tuple
// survives, because sorting extra entries can only lower a prefix.
void gen(int q, int r, int first, int n, int type, int from,
         const vector<int> &autos) {
  if (n == 0) {
    if (first == 7) {
      leaf();
      return;
    }
    int c[3] = {7 - q - r, q, r};
    int t = type == 1 ? 2 : 0;
    gen(q, r, first, c[t], t, 0, autos);
    return;
  }
  for (int k = from; k < int(category[type].size()); k++) {
    which[first] = category[type][k];
    int prefix = type == 1 ? 0 : type == 2 ? q : q + r;
    vector<int> stabilizer;
    bool valid = true;
    for (int p : autos) {
      int v[7];
      for (int i = prefix; i <= first; i++)
        v[i] = iso[p][which[i]];
      sort(v + prefix, v + first + 1);
      int d = prefix;
      while (d <= first && v[d] == which[d])
        d++;
      if (d <= first && v[d] < which[d]) {
        valid = false;
        break;
      }
      if (d > first && n == 1)
        stabilizer.push_back(p);
    }
    if (valid)
      gen(q, r, first + 1, n - 1, type, k, n == 1 ? stabilizer : autos);
  }
}
int main() {
  if (A.size() != 301 || B.size() != 90)
    throw runtime_error("partition count");
  for (int i = 0; i < 90; i++) {
    counts c = {};
    for (int z : B[i])
      c[z]++;
    int d = 125 - ways(c, 0);
    if (d < 0 || d > 60 || d % 30)
      throw runtime_error("bad coverage deficit");
    category[d / 30].push_back(i);
  }
  word p;
  iota(p.begin(), p.end(), 0);
  do {
    vector<int> indices;
    for (word u : B) {
      int names[3] = {-1, -1, -1}, n = 0;
      word v;
      for (int x = 0; x < 6; x++) {
        int z = u[p[x]];
        if (names[z] < 0)
          names[z] = n++;
        v[x] = names[z];
      }
      indices.push_back(lower_bound(B.begin(), B.end(), v) - B.begin());
    }
    all.push_back(iso.size());
    iso.push_back(indices);
  } while (next_permutation(p.begin(), p.end()));
  if (category[0].size() != 15 || category[1].size() != 60 ||
      category[2].size() != 15 || iso.size() != 720)
    throw runtime_error("unexpected enumeration");
  cout << "q r | Bob multisets | surviving row assignments at depths 0..6"
       << endl;
  // The three category cover sizes are 125,95,65. Thus the deficit
  // from seven times 125 can be at most 875 - 729 = 146.
  for (int r = 0; r <= 2; r++)
    for (int q = 0; q + 2 * r <= 4; q++) {
      leaves = 0;
      fill(levels, levels + 7, 0);
      gen(q, r, 0, q, 1, 0, all);
      cout << q << " " << r << " | " << leaves << " |";
      for (auto t : levels)
        cout << " " << t;
      cout << endl;
    }
  cout << "PASS 6x7 single zero per block" << endl;
}
