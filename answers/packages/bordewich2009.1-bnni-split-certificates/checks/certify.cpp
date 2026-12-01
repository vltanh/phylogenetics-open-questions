#include <algorithm>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Tree = vector<vector<int>>;
using Edge = pair<int, int>;

vector<Edge> edges(const Tree &t) {
  vector<Edge> result;
  for (int a = 0; a < int(t.size()); ++a)
    for (int b : t[a])
      if (a < b)
        result.emplace_back(a, b);
  return result;
}
void join(Tree &t, int a, int b) {
  t[a].push_back(b);
  t[b].push_back(a);
}
void cut(Tree &t, int a, int b) {
  t[a].erase(find(t[a].begin(), t[a].end(), b));
  t[b].erase(find(t[b].begin(), t[b].end(), a));
}
string rooted(const Tree &t, int a, int p) {
  vector<string> parts;
  for (int b : t[a])
    if (b != p)
      parts.push_back(rooted(t, b, a));
  sort(parts.begin(), parts.end());
  string s = "(";
  for (const auto &x : parts)
    s += x;
  return s + ")";
}
// Minimize rooted parenthesis encodings over all vertices, ignoring leaf names.
string shape(const Tree &t) {
  string best = "z";
  for (int i = 0; i < int(t.size()); ++i)
    best = min(best, rooted(t, i, -1));
  return best;
}
vector<Tree> shapes(int n) {
  Tree star(4);
  for (int a = 0; a < 3; ++a)
    join(star, a, 3);
  vector<Tree> level{star};
  for (int k = 4; k <= n; ++k) {
    map<string, Tree> next;
    for (const auto &t : level)
      for (auto [a, b] : edges(t)) {
        int v = t.size();
        Tree u = t;
        u.resize(v + 2);
        cut(u, a, b);
        join(u, a, v);
        join(u, b, v);
        join(u, v, v + 1);
        next.emplace(shape(u), u);
      }
    level.clear();
    for (auto &kv : next)
      level.push_back(kv.second);
  }
  return level;
}
// Canonical bit for the side not containing the last leaf.
int side(const Tree &t, const vector<int> &labels, int a, int p) {
  if (labels[a] >= 0)
    return 1 << labels[a];
  int result = 0;
  for (int b : t[a])
    if (b != p)
      result |= side(t, labels, b, a);
  return result;
}
// Exact cut-metric Pauplin scores multiplied by 2^(n-1).
vector<int> cut_scores(const Tree &t, const vector<int> &lab, int n) {
  const int all = 1 << n;
  vector<int> scores(all / 2);
  for (int a = 0; a < int(t.size()); ++a)
    if (lab[a] >= 0) {
      vector<Edge> todo{{a, -1}};
      vector<int> depth(t.size());
      while (!todo.empty()) {
        auto [u, p] = todo.back();
        todo.pop_back();
        if (lab[u] > lab[a]) {
          int w = 1 << (n - depth[u]); // common scale times Pauplin weight
          for (int m = 1; m < all / 2; ++m)
            if (((m >> lab[u]) ^ (m >> lab[a])) & 1)
              scores[m] += w;
        }
        for (int b : t[u])
          if (b != p) {
            depth[b] = depth[u] + 1;
            todo.emplace_back(b, u);
          }
      }
    }
  return scores;
}
// Each list is the set of internal edges of a rooted binary clade (including
// its stem).
using SplitList = vector<int>;
// Anchor the unrooted tree at its last leaf. For every nontrivial descendant
// clade, require its least bit in the first child to break child-swap symmetry.
vector<vector<SplitList>> rooted_lists(int n) {
  int full = (1 << (n - 1)) - 1;
  vector<vector<SplitList>> lists(full + 1);
  for (int m = 1; m <= full; ++m) {
    if (!(m & (m - 1))) {
      lists[m].emplace_back();
      continue;
    }
    for (int a = (m - 1) & m; a; a = (a - 1) & m) {
      int b = m ^ a;
      if (!(a & (m & -m)))
        continue;
      for (const auto &x : lists[a])
        for (const auto &y : lists[b]) {
          SplitList s = x;
          s.insert(s.end(), y.begin(), y.end());
          if (m != full)
            s.push_back(m);
          lists[m].push_back(move(s));
        }
    }
  }
  return lists;
}
// Trees with a shared edge reduce to smaller ports in the manuscript.
int main(int argc, char **argv) {
  if (argc != 2) {
    cerr << "usage: certify LEAVES (4..10)\n";
    return 2;
  }
  int n = stoi(argv[1]);
  if (n < 4 || n > 10)
    return 2;
  constexpr int denominator = 6;
  auto lists = rooted_lists(n);
  int full = (1 << (n - 1)) - 1;
  long long larger = 0;
  long long tried = 0, one = 0, two = 0, three = 0, miss = 0, common = 0;
  for (const auto &t : shapes(n)) {
    vector<int> lab(t.size(), -1);
    int j = 0;
    for (int i = 0; i < int(t.size()); ++i)
      if (t[i].size() == 1)
        lab[i] = j++;
    auto base = cut_scores(t, lab, n);
    vector<vector<int>> gain;
    set<int> old;
    for (auto [a, b] : edges(t))
      if (lab[a] < 0 && lab[b] < 0) {
        int m = side(t, lab, a, b);
        if (m > full)
          m ^= (1 << n) - 1;
        old.insert(m);
        int u =
            *find_if(t[a].begin(), t[a].end(), [&](int k) { return k != b; });
        for (int v : t[b])
          if (v != a) {
            Tree nb = t;
            cut(nb, a, u);
            cut(nb, b, v);
            join(nb, a, v);
            join(nb, b, u);
            auto score = cut_scores(nb, lab, n);
            for (int m = 0; m <= full; ++m)
              score[m] = base[m] - score[m];
            gain.push_back(move(score));
          }
      }
    for (auto &splits : lists[full]) {
      if (any_of(splits.begin(), splits.end(),
                 [&](int m) { return old.count(m); })) {
        ++common;
        continue;
      }
      ++tried;
      auto checks = [&](int a, int b, int c) {
        int sum = 0;
        for (int m : splits) {
          int val =
              gain[a][m] + (b < 0 ? 0 : gain[b][m]) + (c < 0 ? 0 : gain[c][m]);
          if (val < 0)
            return false;
          sum += val;
        }
        if (sum * denominator < (1 << (n - 1)) * (1 + (b >= 0) + (c >= 0)))
          return false;

        return sum > 0;
      };
      // First try short certificates. Repeated moves give rational weights.
      int q = gain.size();
      bool ok = false;
      for (int a = 0; a < q && !ok; ++a)
        if (checks(a, -1, -1)) {
          ++one;
          ok = true;
        }
      for (int a = 0; a < q && !ok; ++a)
        for (int b = a + 1; b < q && !ok; ++b)
          if (checks(a, b, -1)) {
            ++two;
            ok = true;
          }
      for (int a = 0; a < q && !ok; ++a)
        for (int b = a; b < q && !ok; ++b)
          for (int c = b; c < q && !ok; ++c)
            if (checks(a, b, c)) {
              ++three;
              ok = true;
            }
      // Try nondecreasing multisets of four through six moves only if needed.
      if (!ok) {
        vector<int> sums(splits.size());
        auto extend = [&](auto &&self, int lower, int depth,
                          int total) -> bool {
          if (depth == 0) {
            if (any_of(sums.begin(), sums.end(), [](int x) { return x < 0; }))
              return false;
            return accumulate(sums.begin(), sums.end(), 0) * denominator >=
                   total * (1 << (n - 1));
          }
          for (int i = lower; i < q; ++i) {
            for (int j = 0; j < (int)splits.size(); ++j)
              sums[j] += gain[i][splits[j]];
            if (self(self, i, depth - 1, total))
              return true;
            for (int j = 0; j < (int)splits.size(); ++j)
              sums[j] -= gain[i][splits[j]];
          }
          return false;
        };
        for (int k = 4; !ok && k <= 6; ++k)
          if (extend(extend, 0, k, k)) {
            ++larger;
            ok = true;
          }
      }
      if (!ok) {
        ++miss;
        if (miss <= 3) {
          cerr << "uncovered " << n << " W";
          for (int m : old)
            cerr << " " << m;
          cerr << " T";
          for (int m : splits)
            cerr << " " << m;
          cerr << "\n";
          for (auto &g : gain) {
            for (int m : splits)
              cerr << g[m] << " ";
            cerr << "\n";
          }
        }
      }
    }
  }
  long long expectedTrees = 1;
  for (int i = 4; i <= n; ++i)
    expectedTrees *= 2 * i - 5;
  const int expectedShapes[] = {1, 1, 2, 2, 4, 6, 11};
  if ((int)shapes(n).size() != expectedShapes[n - 4] ||
      (long long)lists[full].size() != expectedTrees ||
      common + tried != expectedTrees * expectedShapes[n - 4] ||
      tried != one + two + three + larger + miss)
    throw runtime_error("incomplete enumeration");
  cout << n << " shapes=" << shapes(n).size() << " trees=" << lists[full].size()
       << " shared=" << common << " tested=" << tried << " single=" << one
       << " pair=" << two << " triple=" << three << " longer=" << larger
       << " undecided=" << miss << "\n";
  return miss != 0;
}
