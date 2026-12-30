#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Word = uint64_t;
using Clades = array<uint8_t, 6>;
using Map = array<uint8_t, 256>;
using History = vector<int>;
using Bits = vector<Word>;
// A topology is its sorted proper clade masks. The omitted root is 255.
// The permutation tables act on every leaf subset, including singletons.
vector<Map> perm, inv;
struct Id {
  Clades tree;
  int shape, p;
};
struct Record {
  int exit;
  History pops;
};
struct Shape {
  Clades tree;
  int N, rank, id;
  vector<uint8_t> own, values;
  vector<Word> classBit, obstruction;
  vector<vector<unsigned short>> wins;
};
struct Tree {
  int mask;
  vector<int> nodes;
  vector<int> profile;
  vector<Record> records;
};
vector<Shape> shapes;
vector<Id> ids;
unordered_map<Word, int> indexOf;
int M;
Word encode(const Clades &tree) {
  Word s = 0;
  for (auto i : tree)
    s = s * 256 + i;
  return s;
}
Clades applyPerm(const Clades &tree, const Map &p) {
  Clades s;
  for (int i = 0; i < 6; i++)
    s[i] = p[tree[i]];
  sort(s.begin(), s.end());
  return s;
}
void permutationTables() {
  array<int, 8> p;
  iota(p.begin(), p.end(), 0);
  do {
    Map P = {}, A = {};
    for (int j = 1; j < 256; j++)
      P[j] = P[j & (j - 1)] | (1 << p[countr_zero(unsigned(j))]);
    for (int j = 0; j < 256; j++)
      A[P[j]] = j;
    perm.push_back(P);
    inv.push_back(A);
  } while (next_permutation(p.begin(), p.end()));
}
// Child sizes and postorder profiles fix a plane presentation of each shape.
// A population receiving a lineages contributes a-b successive event slots.
vector<Tree> trees(int n, int first) {
  if (n == 1)
    return {{1 << first, {}, {}, {{1, {}}}}};
  vector<Tree> out;
  for (int k = 1; k <= n / 2; k++) {
    auto L = trees(k, first), R = trees(n - k, first + k);
    for (auto &l : L)
      for (auto &r : R) {
        if (2 * k == n && l.profile > r.profile)
          continue;
        Tree t{l.mask | r.mask, l.nodes, l.profile, {}};
        t.nodes.insert(t.nodes.end(), r.nodes.begin(), r.nodes.end());
        t.nodes.push_back(t.mask);
        t.profile.insert(t.profile.end(), r.profile.begin(), r.profile.end());
        t.profile.push_back(n);
        for (auto &u : l.records)
          for (auto &v : r.records) {
            int a = u.exit + v.exit;
            for (int b = 1; b <= (n == 8 ? 1 : a); b++) {
              Record h{b, u.pops};
              h.pops.insert(h.pops.end(), v.pops.begin(), v.pops.end());
              h.pops.insert(h.pops.end(), a - b, t.mask);
              t.records.push_back(std::move(h));
            }
          }
        out.push_back(std::move(t));
      }
  }
  return out;
}
// For one vector of population counts, choose compatible lineage pairs in
// postorder. The last pair is forced and produces the common root.
struct GeneCount {
  int N;
  vector<uint8_t> &values;
  const History &pops;
  int y;
  Clades clades{};
  int lines[8] = {1, 2, 4, 8, 16, 32, 64, 128};
  void visit(int k) {
    if (k == 6) {
      auto c = clades;
      sort(c.begin(), c.end());
      int g = indexOf.at(encode(c));
      uint8_t &x = values[g * N + y];
      if (x == 255)
        throw overflow_error("history count");
      x++;
      return;
    }
    int a = 8 - k, allowed = pops[k];
    for (int i = 0; i < a; i++)
      if (!(lines[i] & ~allowed)) {
        int u = lines[i];
        for (int j = i + 1; j < a; j++)
          if (!(lines[j] & ~allowed)) {
            int v = lines[j];
            clades[k] = u | v;
            lines[i] = u | v;
            lines[j] = lines[a - 1];
            visit(k + 1);
            lines[j] = v;
          }
        lines[i] = u;
      }
  }
};
void enumerateHistories() {
  auto ts = trees(8, 0);
  indexOf.reserve(180000);
  shapes.resize(ts.size());
  for (int i = 0; i < (int)ts.size(); i++) {
    auto &s = shapes[i];
    for (int j = 0; j < 6; j++)
      s.tree[j] = ts[i].nodes[j];
    sort(s.tree.begin(), s.tree.end());
    for (int k = 0; k < (int)perm.size(); k++) {
      Clades t = applyPerm(s.tree, perm[k]);
      auto [it, fresh] = indexOf.emplace(encode(t), ids.size());
      if (fresh)
        ids.push_back({t, i, k});
    }
    s.id = indexOf.at(encode(s.tree));
  }
  M = ids.size();
  if (M != 135135)
    throw logic_error("incomplete topology set");
  vector<int> rootCounts(M, -1);
  cout << "species " << M << " shapes " << ts.size() << endl;
  for (int i = 0; i < (int)ts.size(); i++) {
    auto &s = shapes[i];
    auto &records = ts[i].records;
    s.N = records.size();
    s.values.resize(s.N * M);
    int root = -1;
    for (int y = 0; y < s.N; y++) {
      if (records[y].pops.size() != 7 || records[y].pops.back() != 255)
        throw logic_error("population profile");
      if (records[y].pops[0] == 255)
        root = y;
      GeneCount c{s.N, s.values, records[y].pops, y};
      c.visit(0);
    }
    // Independent normalization by the product of available pair counts.
    vector<int> totals(s.N);
    for (int j = 0; j < M; j++)
      for (int y = 0; y < s.N; y++)
        totals[y] += s.values[j * s.N + y];
    for (int y = 0; y < s.N; y++) {
      int expected = 1;
      vector<int> prior;
      for (int m : records[y].pops) {
        int a = popcount(unsigned(m));
        for (int k : prior)
          if ((k & m) == k)
            a--;
        if (a < 2)
          throw logic_error("invalid entry count");
        expected *= a * (a - 1) / 2;
        prior.push_back(m);
      }
      if (expected != totals[y])
        throw logic_error("wrong mass");
    }
    s.own.assign(s.values.begin() + s.id * s.N, s.values.begin() + (s.id + 1) * s.N);
    s.rank = s.own.at(root);
    s.wins.resize(M);

    for (int j = 0; j < M; j++) {
      for (int y = 0; y < s.N; y++)
        if (s.values[j * s.N + y] > s.own[y])
          s.wins[j].push_back(y);
      int h = s.values[j * s.N + root];
      if (i && rootCounts[j] != h)
        throw logic_error("all-root mismatch");
      rootCounts[j] = h;
    }
  }
}
// Rebuild every integer column from linear extensions, independently of
// the pair-selection recursion. A proper clade becomes available once its
// strict subclades have appeared. The root is forced into the last slot.
struct Rankings {
  const Clades &clades;
  Clades requiresEarlier{}, events{};
  vector<Clades> orders;
  explicit Rankings(const Clades &c) : clades(c) {
    for (int i = 0; i < 6; ++i) {
      if (popcount(clades[i]) < 2 || clades[i] == 255)
        throw logic_error("nonproper clade");
      for (int j = 0; j < i; ++j) {
        int meet = clades[i] & clades[j];
        if (clades[j] >= clades[i] || (meet && meet != clades[j]))
          throw logic_error("nonlaminar tree");
        if (meet)
          requiresEarlier[i] |= 1 << j;
      }
    }
    extend(0, 63);
  }

  void extend(int k, int remaining) {
    if (!remaining) {
      orders.push_back(events);
      return;
    }
    for (int i = 0; i < 6; ++i) {
      if (!(remaining & (1 << i)) || (remaining & requiresEarlier[i]))
        continue;
      events[k] = clades[i];
      extend(k + 1, remaining ^ (1 << i));
    }
  }
};

// A bit in the table denotes a population profile admitting the indicated
// event at a given position. Intersect these sets along one linear extension.
struct ProfileBlock {
  Word admits[6][256]{};
};

void compareRankings() {
  vector<vector<Clades>> ranks;
  long long extensions = 0;
  for (const auto &id : ids) {
    Rankings r(id.tree);
    if (int(r.orders.size()) != shapes[id.shape].rank)
      throw logic_error("ranking count");
    extensions += r.orders.size();
    ranks.push_back(std::move(r.orders));
  }
  int allPairs = 1;
  for (int j = 2; j <= 8; ++j)
    allPairs *= j * (j - 1) / 2;
  if (extensions != allPairs)
    throw logic_error("all-root linear extensions");
  auto ts = trees(8, 0);
  for (size_t h = 0; h < ts.size(); ++h) {
    const auto &s = shapes[h];
    int blocks = (s.N + 63) / 64;
    vector<ProfileBlock> grid(blocks);
    set<History> seen;
    for (int y = 0; y < s.N; ++y) {
      const auto &pops = ts[h].records.at(y).pops;
      if (!seen.insert(pops).second)
        throw logic_error("repeated profile");
      for (int position = 0; position < 6; ++position)
        for (int mask = 1; mask < 255; ++mask)
          if ((mask | pops[position]) == pops[position])
            grid[y / 64].admits[position][mask] |= Word(1) << (y % 64);
    }
    vector<int> hits(blocks * 64);
    for (int j = 0; j < M; ++j) {
      fill(hits.begin(), hits.end(), 0);
      for (const auto &order : ranks[j]) {
        for (int k = 0; k < blocks; ++k) {
          const auto &valid = grid[k].admits;
          Word legal = ~Word(0);
          for (int a = 0; a < 6; ++a)
            legal &= valid[a][order[a]];
          for (; legal; legal &= legal - 1)
            ++hits[64 * k + countr_zero(legal)];
        }
      }
      for (int y = 0; y < s.N; ++y)
        if (hits[y] != s.values[j * s.N + y])
          throw logic_error("linear extensions disagree with pair choices");
    }
  }
}

// For gains P and Q, seek a multiplier lambda with P + lambda Q <= 0.
// The strongest lower bound is x/u and the strongest reciprocal lower
// bound is y/v. Both rivals have a strictly positive gain in some row.
bool compatibleAtSource(const Shape &s, int a, int b) {
  auto A = s.values.data() + a * s.N, B = s.values.data() + b * s.N;
  int x = 0, u = 1, y = 0, v = 1;
  for (int k : s.wins[a]) {
    int P = A[k] - s.own[k], Q = s.own[k] - B[k];
    if (Q <= 0)
      return true;
    if (P * u > Q * x) {
      x = P;
      u = Q;
    }
  }
  for (int k : s.wins[b]) {
    int P = B[k] - s.own[k], Q = s.own[k] - A[k];
    if (Q <= 0)
      return true;
    if (P * v > Q * y) {
      y = P;
      v = Q;
    }
  }
  return x * y > u * v;
}
int orientedGene(const Id &u, const Id &v) { return indexOf.at(encode(applyPerm(v.tree, inv[u.p]))); }
// The rank d (n-1)! + r inserts label n-1 at position d in rank r.
vector<int> insertionOrder(int n, int rank) {
  if (n == 0)
    return {};
  int step = 1;
  for (int i = 2; i < n; i++)
    step *= i;
  auto v = insertionOrder(n - 1, rank % step);
  v.insert(v.begin() + rank / step, n - 1);
  return v;
}
int lookupPosition(int p) {
  if (p < 0 || p >= 40320 * int(shapes.size()))
    throw logic_error("position out of range");
  auto a = insertionOrder(8, p % 40320);
  Map tab = {};
  for (int m = 1; m < 256; m++)
    tab[m] = tab[m & (m - 1)] | (1 << a[countr_zero(unsigned(m))]);
  return indexOf.at(encode(applyPerm(shapes.at(p / 40320).tree, tab)));
}

// Assign one bit to each distinct rival count vector used in the
// certificate. Every column of the table is compared for exact equality.
void readMixtures() {
  vector<unordered_map<string, Word>> columns(shapes.size());
  int index, len;
  while (cin >> index) {
    if (!(cin >> len) || len <= 0 || len > 64)
      throw logic_error("mixture size");
    auto &s = shapes.at(index);
    auto &table = columns.at(index);
    vector<long long> gap(s.N);
    Word mask = 0;
    for (int j = 0; j < len; j++) {
      int w, p;
      if (!(cin >> w >> p) || w <= 0 || w > 1000000)
        throw logic_error("mixture term");
      auto counts = s.values.data() + s.N * lookupPosition(p);
      for (int y = 0; y < s.N; y++)
        gap[y] += 1LL * w * (counts[y] - s.own[y]);
      string key(reinterpret_cast<const char *>(counts), s.N);
      if (!table.contains(key)) {
        auto b = table.size();
        if (b >= 64)
          throw overflow_error("column dictionary");
        table[key] = Word(1) << b;
      }
      mask |= table.at(key);
    }
    if (*max_element(gap.begin(), gap.end()) > 0)
      throw logic_error("invalid mixture");
    s.obstruction.push_back(mask);
  }
  if (!cin.eof())
    throw logic_error("input syntax");
  for (int i = 0; i < int(shapes.size()); i++) {
    auto &s = shapes[i];
    if (s.obstruction.empty())
      continue;
    s.classBit.resize(M);
    for (int j = 0; j < M; j++) {
      string key(reinterpret_cast<const char *>(s.values.data() + s.N * j), s.N);
      auto it = columns[i].find(key);
      if (it != columns[i].end())
        s.classBit[j] = it->second;
    }
  }
}
long long excluded = 0;
struct Search {
  vector<Id> nodes;
  vector<Bits> adj;
  vector<vector<int>> rows;
  vector<int> order, reverseCenter;
  int n, W, pivot;
  static constexpr int target = 15;
  vector<int> active, chosen;
  bool blocks(const Shape &s, Word mask) const {
    for (auto key : s.obstruction)
      if ((mask & key) == key)
        return true;
    return false;
  }
  bool covered() const {
    auto &s = shapes[pivot];
    if (!s.obstruction.empty()) {
      Word mask = 0;
      for (int v : chosen)
        mask |= s.classBit[active[order[v]]];
      if (blocks(s, mask))
        return true;
    }
    for (int v : chosen) {
      auto &u = shapes[nodes[v].shape];
      if (u.obstruction.empty())
        continue;
      Word mask = u.classBit[reverseCenter[order[v]]];
      for (int j : chosen)
        if (v != j)
          mask |= u.classBit.at(rows[v][j]);
      if (blocks(u, mask))
        return true;
    }
    return false;
  }
  inline bool feasible(int a, int b, int c) {
    int i = rows[a][b], j = rows[a][c];
    if (i < 0 || j < 0)
      throw logic_error("nonedge in clique");
    auto &s = shapes[nodes[a].shape];
    return compatibleAtSource(s, i, j);
  }
  // Enforce the pair test with each member of the triple as the source.
  void prune(Bits &q, int v) {
    for (int u : chosen) {
      for (int a = 0; a < W; a++) {
        for (Word bits = q[a]; bits; bits &= bits - 1) {
          int z = countr_zero(bits), w = 64 * a + z;
          if (!(feasible(v, u, w) && feasible(u, v, w) && feasible(w, u, v))) {
            q[a] ^= Word(1) << z;
          }
        }
      }
    }
  }
  vector<pair<int, int>> color(Bits p) {
    vector<pair<int, int>> out;
    Bits q(W);
    int color = 0;
    while (true) {
      color++;
      q = p;
      bool any = false;
      for (int a = 0; a < W; ++a)
        while (q[a]) {
          int z = countr_zero(q[a]), v = 64 * a + z;
          any = true;
          out.emplace_back(v, color);
          q[a] ^= Word(1) << z;
          p[a] ^= Word(1) << z;
          auto &ad = adj[v];
          for (int k = a; k < W; k++)
            q[k] &= ~ad[k];
        }
      if (!any)
        return out;
    }
  }
  // Process color classes in reverse. A surviving prefix with c classes
  // contains at most c further vertices of a clique.
  void rec(Bits p) {
    int s = chosen.size();
    if (s == target) {
      if (!covered())
        throw logic_error("unexcluded sixteen-member family");
      ++excluded;
      return;
    }
    auto O = color(p);
    Bits q(W);
    while (!O.empty()) {
      auto [v, c] = O.back();
      O.pop_back();
      if (c + s < target)
        return;
      int cnt = 0;
      auto &A = adj[v];
      p[v / 64] ^= Word(1) << (v % 64);
      for (int j = 0; j < W; j++) {
        q[j] = A[j] & p[j];
        cnt += popcount(q[j]);
      }
      if (s + 1 + cnt < target)
        continue;
      if (s)
        prune(q, v);
      chosen.push_back(v);
      rec(q);
      chosen.pop_back();
    }
  }
  void run(int i) {
    pivot = i;
    auto &s = shapes[i];
    // Every family has a member maximizing the pair (all-root count, shape index).
    for (int j = 0; j < M; j++) {
      const auto &u = ids[j];
      if (shapes[u.shape].rank > s.rank || (shapes[u.shape].rank == s.rank && u.shape > i))
        continue;
      if (s.wins[j].empty())
        continue;
      int rev = orientedGene(u, ids[s.id]);
      if (shapes[u.shape].wins[rev].empty())
        continue;
      active.push_back(j);
      reverseCenter.push_back(rev);
    }
    n = active.size();
    W = (n + 63) / 64;
    vector<int> degree(n, 0);
    vector<vector<int>> R(n, vector<int>(n, -1));
    int edges = 0;
    for (int j = 0; j < n; j++) {
      auto &u = ids[active[j]];
      auto &a = shapes[u.shape];
      for (int k = 0; k < j; k++) {
        auto &v = ids[active[k]];
        auto &b = shapes[v.shape];
        if (!compatibleAtSource(s, active[j], active[k]))
          continue;
        int uv = orientedGene(u, v);
        if (a.wins[uv].empty() || !compatibleAtSource(a, uv, reverseCenter[j]))
          continue;
        int vu = orientedGene(v, u);
        if (b.wins[vu].empty() || !compatibleAtSource(b, vu, reverseCenter[k]))
          continue;
        edges++;
        degree[j]++;
        degree[k]++;
        R[j][k] = uv;
        R[k][j] = vu;
      }
    }
    order.resize(n);
    iota(order.begin(), order.end(), 0);
    stable_sort(order.begin(), order.end(), [&](int a, int b) { return degree[a] > degree[b]; });
    adj.assign(n, Bits(W, 0));
    rows.assign(n, vector<int>(n, -1));
    Bits P(W);
    for (int a = 0; a < n; a++) {
      int j = order[a];
      nodes.push_back(ids[active[j]]);
      P[a / 64] |= Word(1) << (a % 64);
      for (int b = 0; b < n; b++) {
        int k = order[b];
        if (R[j][k] != -1)
          adj[a][b / 64] |= Word(1) << (b % 64);
        rows[a][b] = R[j][k];
      }
    }
    auto before = excluded;
    rec(P);
    cout << i << " " << s.rank << " " << n << " " << edges << " " << excluded - before << "\n";
  }
};
int main() {
  permutationTables();
  enumerateHistories();
  compareRankings();
  readMixtures();
  cout << "shape ranks candidates edges excluded\n";
  for (int i = 0; i < int(shapes.size()); i++)
    Search{}.run(i);
  cout << "All sixteen-member families excluded. Weighted tests " << excluded << endl;
}
