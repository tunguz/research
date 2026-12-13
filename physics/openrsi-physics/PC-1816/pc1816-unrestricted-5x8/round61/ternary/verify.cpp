// Exact support elimination for the three ternary inputs on each side.
// A bit set in a row means a forbidden answer, never a compatible one.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;

using U = unsigned long long;
static_assert(sizeof(U) == 8);
int row[9], word[27], contained[512], disjoint[512];
int profile[64];
U at_most_one[512], avoid[512], one, can_reply[64];
long long checks, packed;
int fourth_bob;

// Pack a multiset of masks with no pair sharing two bits.
// A mask of size zero or one can be repeated freely.
bool can_pack(U masks, int need = 4) {
  if (!need || masks & one)
    return true;
  if (__builtin_popcountll(masks) < need)
    return false;
  while (masks) {
    int h = __builtin_ctzll(masks);
    masks &= masks - 1;
    if (can_pack(masks & at_most_one[profile[h]], need - 1))
      return true;
  }
  return false;
}
bool select_a(const int *f, int n, int need) {
  if (!need)
    return true;
  for (int i = 0; i < n; i++) {
    if (__builtin_popcount(f[i]) <= 1)
      return true;
    int g[64], z = 0;
    for (int j = i + 1; j < n; j++)
      if (__builtin_popcount(f[i] & f[j]) <= 1)
        g[z++] = f[j];
    if (select_a(g, z, need - 1))
      return true;
  }
  return false;
}
// Enumerate Bob's last group, adding those columns to the core.
// Each possible fourth Alice answer then has a minimal forced row.
// Test every such row against the nine original rows and against its peers.
bool extend(U bob_options, U alice_options, int k = 0) {
  static int rows[9], e[4];
  if (k < fourth_bob) {
    for (U v = bob_options; v; v &= v - 1) {
      int i = __builtin_ctzll(v);
      e[k] = i;
      if (extend(v & at_most_one[profile[i]], alice_options, k + 1))
        return true;
    }
    return false;
  }
  for (int i = 0; i < 9; i++) {
    int w = row[i];
    for (int j = 0; j < fourth_bob; j++)
      if (profile[e[j]] >> i & 1)
        w |= 512 << j;
    rows[i] = w;
  }
  int f[64], n = 0;
  for (U v = alice_options; v; v &= v - 1) {
    int i = __builtin_ctzll(v), w = profile[i];
    for (int j = 0; j < fourth_bob; j++)
      if (!(can_reply[e[j]] >> i & 1))
        w |= 512 << j;
    bool ok = true;
    for (int r : rows)
      if (__builtin_popcount(w & r) > 1)
        ok = false;
    if (ok)
      f[n++] = w;
  }
  return select_a(f, n, 4);
}

// good[x] is the mask of compatible Bob triples for Alice triple x.
// For a last Bob answer k, used is the union over triples that avoid k.
// can_reply[k] lists Alice profiles for which no such triple pair survives.
// All other pairs of profiles force a zero in the fourth block.
void check() {
  checks++;
  int good[27] = {};
  for (int x = 0; x < 27; x++) {
    int b = word[x], r = 0;
    for (int u = b; u; u &= u - 1)
      r |= row[__builtin_ctz(u)];
    good[x] = contained[511 ^ r];
  }
  U alice_domain = 0, bob_domain = 0;
  int col[9] = {};
  for (int i = 0; i < 9; i++)
    for (int s = row[i]; s; s &= s - 1)
      col[__builtin_ctz(s)] |= 1 << i;
  U possible_bob = ~0ULL, possible_alice = ~0ULL;
  for (int j = 0; j < 9; j++) {
    possible_bob &= at_most_one[col[j]];
    possible_alice &= at_most_one[row[j]];
  }
  for (U hh = possible_bob; hh; hh &= hh - 1) {
    int k = __builtin_ctzll(hh);
    int used = 0;
    for (int u = disjoint[profile[k]]; u; u &= u - 1)
      used |= good[__builtin_ctz(u)];
    U b = possible_alice;
    for (int u = used; u && b; u &= u - 1)
      b &= ~avoid[word[__builtin_ctz(u)]];
    if (b) {
      bob_domain |= 1ULL << k;
      alice_domain |= b;
      can_reply[k] = b;
    }
  }

  if (!alice_domain || !can_pack(alice_domain, 4) ||
      !can_pack(bob_domain, fourth_bob))
    return;
  packed++;
  if (extend(bob_domain, alice_domain)) {
    cerr << "Surviving extension for rows";
    for (int v : row)
      cerr << " " << v;
    cerr << "\n";
    exit(1);
  }
}
int sizes[9], nr[3], nc[3];
vector<array<int, 3>> adj[4][3][3];
// A one-edge partial matching names its covered endpoints. A two-edge
// matching names its omitted endpoints. Use names in order of first use.
void dfs(int n = 0) {
  if (n == 9) {
    check();
    return;
  }
  int i = n / 3, j = n % 3, sz = sizes[n];
  int left = sz == 1 || sz == 2 ? min(2, nr[i]) : 0;
  int right = sz == 1 || sz == 2 ? min(2, nc[j]) : 0;
  for (int a = 0; a <= left; a++)
    for (int b = 0; b <= right; b++) {
      int r = nr[i], c = nc[j];
      if (sz == 1 || sz == 2) {
        nr[i] = max(r, a + 1);
        nc[j] = max(c, b + 1);
      }
      for (auto v : adj[sz][a][b]) {
        for (int k = 0; k < 3; k++)
          row[3 * i + k] |= v[k] << (3 * j);
        bool ok = true;
        for (int k = 3 * i; k < 3 * i + 3 && ok; k++)
          for (int h = 0; h < 3 * i; h++)
            if (__builtin_popcount(row[k] & row[h]) > 1) {
              ok = false;
              break;
            }
        if (ok)
          dfs(n + 1);
        for (int k = 0; k < 3; k++)
          row[3 * i + k] ^= v[k] << (3 * j);
      }
      nr[i] = r;
      nc[j] = c;
    }
}
int main() {
  for (int i = 0; i < 64; i++) {
    int b = 0;
    for (int j = 0; j < 3; j++) {
      int t = (i >> (2 * j)) & 3;
      if (t)
        b |= 1 << (3 * j + t - 1);
    }
    profile[i] = b;
    if (__builtin_popcount(b) <= 1)
      one |= 1ULL << i;
    for (int s = 0; s < 512; s++) {
      if (!(s & b))
        avoid[s] |= 1ULL << i;
      if (__builtin_popcount(s & b) < 2)
        at_most_one[s] |= 1ULL << i;
    }
  }

  for (int k = 0; k < 27; k++)
    word[k] = (1 << (k % 3)) | (8 << ((k / 3) % 3)) | (64 << (k / 9));
  for (int s = 0; s < 512; s++)
    for (int k = 0; k < 27; k++) {
      if ((s & word[k]) == word[k])
        contained[s] |= 1 << k;
      if (!(s & word[k]))
        disjoint[s] |= 1 << k;
    }
  for (int a : {0, 1, 2, 4})
    for (int b : {0, 1, 2, 4})
      for (int c : {0, 1, 2, 4}) {
        if ((a & b) || (b & c) || (a & c))
          continue;
        int t = a | b | c, z = __builtin_popcount(t),
            r = !!a + 2 * !!b + 4 * !!c;
        int l = z == 1 ? __builtin_ctz(r) : z == 2 ? __builtin_ctz(7 ^ r) : 0;
        int h = z == 1 ? __builtin_ctz(t) : z == 2 ? __builtin_ctz(7 ^ t) : 0;
        adj[z][l][h].push_back({a, b, c});
      }

  string line;
  int count = 0;
  while (cin >> line) {
    if (line.size() != 9 || line.find_first_not_of("0123*") != string::npos ||
        line.find('*', 1) != string::npos)
      return 2;
    count++;
    for (int i = 0; i < 9; i++)
      sizes[i] = line[i] - '0';
    if (line[0] == '*') {
      // One arrow between ternary inputs. Its extra zero is optional.
      fourth_bob = 4;
      for (int z = 0; z < 2; z++) {
        row[0] = 6;
        row[1] = z;
        nr[0] = 1 + z;
        nc[0] = 1;
        dfs(1);
      }
      row[0] = row[1] = nr[0] = nc[0] = 0;
    } else {
      fourth_bob = 3;
      dfs();
    }
  }
  cout << count << " " << checks << " " << packed << "\n";
}
