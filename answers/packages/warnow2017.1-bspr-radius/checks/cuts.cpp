// Exact cut certificates, with one current tree per shape and all labeled truths.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
constexpr int limit = 12;
using Edge = pair<int, int>;
using Edges = vector<Edge>;
using Cuts = array<int, limit - 3>;
using Weight = array<int, limit * (limit - 1) / 2>;

void require(bool p) {
    if (!p) throw runtime_error("invalid enumeration or missing certificate");
}

vector<int> adjacent(const Edges& tree, int v) {
    vector<int> result;
    for (auto [a,b] : tree) {
        if (a == v) result.push_back(b);
        if (b == v) result.push_back(a);
    }
    return result;
}

string rooted(const Edges& tree, int x, int parent) {
    if (x >= 0) return "*";
    vector<string> children;
    for (int y : adjacent(tree,x)) if (y != parent)
        children.push_back(rooted(tree,y,x));
    sort(children.begin(),children.end());
    string code = "(";
    for (const auto& s : children) code += s;
    return code + ")";
}

string shape(const Edges& tree, int n) {
    string code = "~";
    for (int v = 2-n; v < 0; ++v) code = min(code,rooted(tree,v,0-limit));
    return code;
}

Edges insert(Edges tree, int i, int leaf, int v) {
    auto [a,b] = tree.at(i);
    tree[i] = {a,v};
    tree.emplace_back(v,b);
    tree.emplace_back(v,leaf);
    return tree;
}

map<string,Edges> shapes(int n) {
    if (n == 3) return {{"(***)",{{-1,0},{-1,1},{-1,2}}}};
    map<string,Edges> result;
    for (auto& [key,tree] : shapes(n-1))
        for (int i = 0; i < (int)tree.size(); ++i) {
            auto next = insert(tree,i,n-1,2-n);
            result.emplace(shape(next,n),next);
        }
    return result;
}

Weight weights(const Edges& tree, int n) {
    Weight result{};
    int p = 0;
    for (int u = 0; u < n; ++u) {
        map<int,int> dist{{u,0}};
        vector<int> queue{u};
        for (int i = 0; i < (int)queue.size(); ++i) {
            int v = queue[i];
            for (int w : adjacent(tree,v)) if (!dist.count(w)) {
                dist[w] = dist.at(v) + 1;
                queue.push_back(w);
            }
        }
        require((int)queue.size() == 2*n-2);
        for (int v = u+1; v < n; ++v) {
            int d = dist.at(v);
            require(d >= 2 && d <= n-1);
            result[p++] = 1 << (n-1-d);
        }
    }
    return result;
}

set<Weight> neighbors(const Edges& tree, int n) {
    set<Weight> result;
    for (auto [a,b] : tree) for (int direction : {0,1}) {
        int v = direction ? a : b, w = direction ? b : a;
        if (v >= 0) continue;
        auto sides = adjacent(tree,v);
        require(sides.size() == 3);
        sides.erase(find(sides.begin(),sides.end(),w));
        Edges base;
        for (auto [x,y] : tree) if (x != v && y != v) base.emplace_back(x,y);
        base.emplace_back(sides[0],sides[1]);
        set<int> component{w};
        vector<int> queue{w};
        for (int i = 0; i < (int)queue.size(); ++i)
            for (int y : adjacent(base,queue[i]))
                if (component.insert(y).second) queue.push_back(y);
        for (int i = 0; i < (int)base.size()-1; ++i)
            if (!component.count(base[i].first)) result.insert(weights(insert(base,i,w,v),n));
    }
    require(!result.count(weights(tree,n)));
    require((int)result.size() == 2*(n-3)*(2*n-7));
    return result;
}

struct Test {
    int n;
    vector<vector<int>> gain;
    vector<int> norm;
    uint64_t visited = 0, matches = 0;
    Cuts current{};

    Test(const Edges& tree, int size) : n(size) {
        auto source = weights(tree,n);
        int next = 0;
        for (auto [a,b] : tree) if (a < 0 && b < 0) {
            int mask = 0;
            vector<pair<int,int>> stack{{a,b}};
            while (!stack.empty()) {
                auto [v,prev] = stack.back();
                stack.pop_back();
                if (v >= 0) mask |= 1 << v;
                for (int x : adjacent(tree,v)) if (x != prev) stack.emplace_back(x,v);
            }
            if (mask & 1) mask ^= (1 << n)-1;
            current.at(next++) = mask;
        }
        require(next == n-3);
        sort(current.begin(),current.end());
        for (auto target : neighbors(tree,n)) {
            Weight delta{};
            int penalty = 0;
            for (size_t i = 0; i < source.size(); ++i) {
                delta[i] = source[i] - target[i];
                penalty += abs(delta[i]);
            }
            require(penalty > 0);
            norm.push_back(penalty);
            vector<int> row(1<<n);
            for (int mask = 2; mask < (1<<n); mask += 2) {
                int p = 0;
                for (int i = 0; i < n; ++i)
                    for (int j = i+1; j < n; ++j) {
                        if (((mask>>i) ^ (mask>>j)) & 1) row[mask] += delta[p];
                        ++p;
                    }
            }
            gain.push_back(move(row));
        }
    }

    void check(Cuts truth) {
        ++visited;
        for (size_t j = 0; j < gain.size(); ++j) {
            int total = 0;
            const auto& g = gain[j];
            int i = 0;
            for (; i < n-3; ++i) {
                int v = g[truth[i]];
                if (v < 0) break;
                total += v;
            }
            if (i == n-3 && 2*total >= norm[j]) return;
        }
        sort(truth.begin(),truth.end());
        if (truth != current) {
            cerr << "No single move certified for current and true split masks\n";
            for (auto cuts : {current,truth}) {
                for (int mask : cuts) if (mask) cerr << mask << ' ';
                cerr << '\n';
            }
            throw runtime_error("uncertified pair");
        }
        ++matches;
    }

    // Orient clades away from leaf zero. Inserting the next leaf at the
    // root edge gives the former full nonroot set as a new internal side.
    void visit(Cuts cuts, int leaves) {
        if (leaves == n) {
            check(cuts);
            return;
        }
        if (leaves >= limit || leaves < 3) throw runtime_error("invalid size");
        int bit = 1 << leaves;
        int count = leaves-3;
        Cuts child = cuts;
        child.at(count) = bit-2;
        visit(child,leaves+1);
        // Every other edge has a singleton or an internal clade below it.
        for (int i = 1; i < leaves+count; ++i) {
            int clade = i < leaves ? 1 << i : cuts.at(i-leaves);
            child.at(count) = clade | bit;
            for (int k = 0; k < count; ++k) {
                int old = cuts.at(k);
                child.at(k) = (old != clade && (old & clade) == clade) ? old | bit : old;
            }
            visit(child,leaves+1);
        }
    }
};

int main(int argc, char** argv) {
    int top = argc > 1 ? stoi(argv[1]) : limit;
    require(4 <= top && top <= limit);
    uint64_t labeled = 1;
    for (int n = 4; n <= top; ++n) {
        labeled *= 2*n-5;
        auto trees = shapes(n);
        uint64_t certified = 0;
        vector<Edges> reps;
        for (const auto& entry : trees) reps.push_back(entry.second);
#ifdef _OPENMP
#pragma omp parallel for schedule(dynamic) reduction(+:certified)
#endif
        for (int i = 0; i < (int)reps.size(); ++i) {
            Test t(reps[i],n);
            t.visit({},3);
            require(t.visited == labeled && t.matches == 1);
            certified += t.visited-1;
        }
        cout << n << ' ' << trees.size() << ' ' << labeled << ' ' << certified << endl;
    }
}
