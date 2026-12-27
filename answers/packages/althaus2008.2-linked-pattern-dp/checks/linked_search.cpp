// Deterministic linked-parsimony search for an abstract finite alphabet.
// Build with a C++20 compiler. Input and output formats are in the README.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <functional>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace std;
using Cost = int64_t;
using Word = uint64_t;
using Bytes = vector<uint8_t>;
using Edge = pair<int,int>;
using Graph = vector<vector<int>>;
using Clock = chrono::steady_clock;

static void require(bool ok, const char* message) {
    if (!ok) throw runtime_error(message);
}

static double elapsed(Clock::time_point start) {
    return chrono::duration<double>(Clock::now() - start).count();
}

static Edge edge(int x, int y) {
    return {min(x,y), max(x,y)};
}

static void link(Graph& g, int x, int y) {
    g[x].push_back(y);
    g[y].push_back(x);
}

static void unlink(Graph& g, int x, int y) {
    require(erase(g[x], y) == 1 && erase(g[y], x) == 1, "Missing edge");
}

struct Data {
    int n, length, alphabet = 1, words;
    Cost jump, unit;
    int original = 0;
    vector<vector<int>> groups;
    vector<Bytes> rows;
    vector<Word> valid;

    void read() {
        require(bool(cin >> n >> length >> jump >> unit), "Expected n, L, numerator and denominator");
        require(n >= 4 && n < numeric_limits<int>::max() / 8 &&
                length >= 0 && length < numeric_limits<int>::max() / 128 &&
                jump >= 0 && unit > 0, "Invalid dimensions or costs");
        Cost safe = numeric_limits<Cost>::max() / (length + 64) / (n + 8);
        require(max(jump, unit) <= safe, "Cost range exceeds the checked integer bound");
        original = n;
        words = (length + 63) / 64;
        valid.assign(words, ~Word(0));
        if (length % 64) valid.back() = (Word(1) << (length % 64)) - 1;
        rows.assign(n, Bytes(length));
        for (auto& row : rows) {
            for (auto& symbol : row) {
                int x;
                require(bool(cin >> x) && x >= 0 && x < 64, "Expected symbols in [0,63]");
                alphabet = max(alphabet, 1+x);
                symbol = uint8_t(x);
            }
        }
    }

    void collapse() {
        // Stable radix passes group equal rows, including the empty alignment.
        vector<int> order(n), tmp(n);
        for (int i = 0; i < n; ++i) order[i] = i;
        for (int j = length; j-- > 0;) {
            array<int, 64> pos{};
            for (int i : order) ++pos[rows[i][j]];
            int begin = 0;
            for (int& end : pos) {
                int size = end;
                end = begin;
                begin += size;
            }
            for (int i : order) tmp[pos[rows[i][j]]++] = i;
            order.swap(tmp);
        }
        for (int i : order) {
            if (groups.empty() || rows[groups.back().front()] != rows[i])
                groups.emplace_back();
            groups.back().push_back(i);
        }
        if (int(groups.size()) == n) {
            groups.clear();
            return;
        }
        for (int k = 0; groups.size() < 4; ++k) {
            while (groups.size() < 4 && groups[k].size() > 1) {
                int i = groups[k].back();
                groups[k].pop_back();
                groups.push_back({i});
            }
        }
        vector<Bytes> kept;
        for (const auto& group : groups) kept.push_back(std::move(rows[group.front()]));
        rows.swap(kept);
        n = int(rows.size());
    }

    static void print_group(const vector<int>& labels, int first, int last) {
        if (last == first+1) {
            cout << labels[first];
            return;
        }
        int mid = first + (last-first)/2;
        cout << '[';
        print_group(labels,first,mid);
        cout << ',';
        print_group(labels,mid,last);
        cout << ']';
    }

    void print_label(int i) const {
        if (i >= n) cout << original + (i-n);
        else if (groups.empty()) cout << i;
        else print_group(groups[i],0,int(groups[i].size()));
    }

    Cost distance(int x, int y) const {
        Cost d = 0;
        for (int i = 0; i < length; ++i) d += rows[x][i] != rows[y][i];
        return d;
    }

    // Each Prim edge introduces the new taxon as a sibling of its parent.
    pair<Graph, Cost> seed() const {
        Graph g(2*n - 2);
        vector<Cost> best(n, length + 1);
        vector<int> parent(n, -1), used(n);
        best[0] = 0;
        Cost weight = 0;
        for (int size = 0; size < n; ++size) {
            int y = -1;
            for (int i = 0; i < n; ++i) {
                if (!used[i] && (y < 0 || best[i] < best[y])) y = i;
            }
            weight += best[y];
            used[y] = 1;
            if (size == 1) {
                link(g, parent[y], y);
            } else if (size > 1) {
                int x = parent[y], z = g[x].front(), internal = n + size - 2;
                unlink(g, x, z);
                link(g, x, internal);
                link(g, y, internal);
                link(g, z, internal);
            }
            for (int i = 0; i < n; ++i) {
                if (used[i]) continue;
                Cost d = distance(i, y);
                if (d < best[i]) {
                    best[i] = d;
                    parent[i] = y;
                }
            }
        }
        return {move(g),weight};
    }
};

struct Message {
    vector<Word> masks;
    Cost cost = 0;
    int leaves = 0;
};

// The bit at a site is set in every state plane allowed by the Fitch message.
struct Fitch {
    const Data& data;
    const Graph& g;
    vector<array<Message,3>> memo;

    Fitch(const Data& data, const Graph& g): data(data), g(g), memo(g.size()) {}

    Message join(const Message& a, const Message& b) const {
        const int q = data.alphabet;
        Message v;
        v.cost = a.cost + b.cost;
        v.leaves = a.leaves + b.leaves;
        v.masks.resize(size_t(q) * data.words);
        for (int i = 0; i < data.words; ++i) {
            Word common = 0;
            const size_t pos = size_t(i) * q;
            for (size_t s = pos; s < pos + q; ++s) {
                v.masks[s] = a.masks[s] & b.masks[s];
                common |= v.masks[s];
            }
            Word change = data.valid[i] & ~common;
            v.cost += popcount(change);
            for (size_t s = pos; s < pos + q; ++s) {
                v.masks[s] |= change & (a.masks[s] | b.masks[s]);
            }
        }
        return v;
    }

    const Message& directed(int u, int parent) {
        auto where = find(g[u].begin(), g[u].end(), parent);
        require(where != g[u].end() && g[u].size() <= 3, "Invalid directed edge");
        Message& v = memo[u][where - g[u].begin()];
        if (v.leaves) return v;
        if (u < data.n) {
            require(g[u].size() == 1, "Nonterminal label");
            v.leaves = 1;
            v.masks.assign(size_t(data.words) * data.alphabet, 0);
            for (int i = 0; i < data.length; ++i) {
                v.masks[size_t(i/64)*data.alphabet + data.rows[u][i]] |= Word(1) << (i%64);
            }
        } else {
            const Message* left = nullptr;
            for (int c : g[u]) {
                if (c == parent) continue;
                const Message& m = directed(c,u);
                if (!left) left = &m;
                else v = join(*left,m);
            }
            require(v.leaves > 0, "Nonbinary internal vertex");
        }
        return v;
    }

    vector<Word> mismatch(const Message& a, const Message& b) const {
        vector<Word> out = data.valid;
        for (int i = 0; i < data.words; ++i) {
            size_t pos = size_t(i)*data.alphabet;
            for (size_t s = pos; s < pos + data.alphabet; ++s) {
                out[i] &= ~(a.masks[s] & b.masks[s]);
            }
        }
        return out;
    }
};

static int bit(const vector<Word>& mask, int i) {
    return int((mask[i/64] >> (i%64)) & 1);
}

using Codes = vector<uint16_t>;

struct Matrix {
    Cost a,b,c,d;
};

struct Lookup {
    const Data& data;
    int width;
    vector<Matrix> cells;

    Lookup(const Data& data, int width): data(data), width(width) {
        // Build by appending the high bit of each edge code in site order.
        for (int w = 1; w <= width; ++w) {
            const int half = 1 << (w-1);
            vector<Matrix> next(4*half*half);
            for (int u = 0; u < 2*half; ++u) {
                for (int v = 0; v < 2*half; ++v) {
                    Cost x = (u >= half) * data.unit, y = (v >= half) * data.unit;
                    Cost j = data.jump;
                    Matrix& m = next[(u << w) | v];
                    if (w == 1) {
                        m = {x, j+y, j+x, y};
                    } else {
                        const auto& p = cells[(u % half)*half + (v % half)];
                        m = {min(p.a,p.b+j)+x, min(p.b,p.a+j)+y,
                             min(p.c,p.d+j)+x, min(p.d,p.c+j)+y};
                    }
                }
            }
            cells = move(next);
        }
    }

    Codes pack(const vector<Word>& bits) const {
        Codes out;
        out.reserve((data.length + width - 1) / width);
        for (int i = 0; i < data.length; i += width) {
            int base = i/64, shift = i%64;
            Word w = bits[base] >> shift;
            if (shift + width > 64 && base + 1 < int(bits.size())) {
                w |= bits[base+1] << (64 - shift);
            }
            out.push_back(uint16_t(w & ((1U << width) - 1U)));
        }
        return out;
    }

    Cost blocked(const Codes& x, const Codes& y) const {
        Cost a = 0, b = 0;
        for (size_t i = 0; i < x.size(); ++i) {
            const auto& m = cells[(x[i] << width) | y[i]];
            Cost t = min(a+m.a,b+m.c);
            b = min(a+m.b,b+m.d);
            a = t;
        }
        return min(a,b);
    }
};

static Cost direct(const Data& data, const Bytes& x, const Bytes& y) {
    Cost a = 0, b = 0;
    for (int i = 0; i < data.length; ++i) {
        Cost t = min(a,b+data.jump) + x[i]*data.unit;
        b = min(b,a+data.jump) + y[i]*data.unit;
        a = t;
    }
    return min(a,b);
}

static pair<Cost,string> trace(const Data& data, const vector<Word>& x, const vector<Word>& y) {
    vector<array<int, 2>> parent(data.length);
    Cost a = 0, b = 0;
    for (int i = 0; i < data.length; ++i) {
        parent[i] = {a > b+data.jump, b < a+data.jump};
        Cost t = min(a,b+data.jump) + bit(x,i)*data.unit;
        b = min(b,a+data.jump) + bit(y,i)*data.unit;
        a = t;
    }
    string out(data.length,'0');
    int k = b < a;
    for (int i = data.length-1; i >= 0; --i) {
        out[i] = char('0'+k);
        k = parent[i][k];
    }
    return {min(a,b),out};
}

static Edge remove_branch(Graph& g, int u, int v) {
    unlink(g,u,v);
    require(g[v].size() == 2, "Expected an internal connector");
    int a = g[v][0], b = g[v][1];
    unlink(g,a,v);
    unlink(g,v,b);
    link(g,a,b);
    return edge(a,b);
}

struct Choices {
    vector<Edge> edges;
    vector<vector<Word>> mismatch;
    Cost base = -1;

    void add(Fitch& fitch, const Message& branch, int x, int y) {
        Message root = fitch.join(fitch.directed(x,y),fitch.directed(y,x));
        Cost score = branch.cost + root.cost;
        if (base < 0) base = score;
        require(base == score, "Baseline depends on the rooting");
        edges.push_back(edge(x,y));
        mismatch.push_back(fitch.mismatch(branch,root));
    }

    void descend(Fitch& fitch, const Message& branch, int x, int parent) {
        for (int y : fitch.g[x]) {
            if (y == parent) continue;
            add(fitch,branch,x,y);
            descend(fitch,branch,y,x);
        }
    }

    Choices(const Data& data, const Graph& tree, Edge cut, const Message& branch) {
        Graph g = tree;
        auto [x,y] = remove_branch(g,cut.first,cut.second);
        Fitch fitch(data,g);
        add(fitch,branch,x,y);
        descend(fitch,branch,x,y);
        descend(fitch,branch,y,x);
        require(int(edges.size()) == 2*(data.n - branch.leaves) - 3,
                "Incorrect number of backbone edges");
    }

    vector<Codes> pack(const Lookup& lut) const {
        vector<Codes> result;
        result.reserve(edges.size());
        for (const auto& row : mismatch) result.push_back(lut.pack(row));
        return result;
    }
};

static vector<int> component(const Graph& g, int start) {
    vector<int> result = {start}, seen(g.size());
    seen[start] = 1;
    for (size_t i = 0; i < result.size(); ++i) {
        for (int v : g[result[i]]) {
            if (!seen[v]) {
                result.push_back(v);
                seen[v] = 1;
            }
        }
    }
    return result;
}

static void print_tree(const Data& data, const Graph& g, const vector<int>& label, int u, int p) {
    if (label[u] >= 0) {
        data.print_label(label[u]);
        return;
    }
    cout << '[';
    int children = 0;
    for (int y : g[u]) {
        if (y == p) continue;
        if (children++) cout << ',';
        print_tree(data,g,label,y,u);
    }
    require(children == 2, "Output has a nonbinary vertex");
    cout << ']';
}

struct Answer {
    Cost score = numeric_limits<Cost>::max(), seed = -1;
    Edge cut, first, second;
    int cuts = 0;
    int64_t pairs = 0;
    string history;

    void consider(const Data& data, const Lookup& lookup, const Choices& options,
                  Edge branch, bool all_pairs) {
        auto masks = options.pack(lookup);
        ++cuts;
        Cost constant = options.base;
        for (auto w : options.mismatch.front()) constant += popcount(w);
        if (seed < 0) seed = constant;
        require(seed == constant, "Seed display changed");
        int left = -1, right = -1;
        for (int i = 0; i < (all_pairs ? int(masks.size())-1 : 1); ++i) {
            for (int j = i+1; j < int(masks.size()); ++j) {
                ++pairs;
                Cost candidate = options.base*data.unit + lookup.blocked(masks[i],masks[j]);
                if (candidate < score) {
                    score = candidate;
                    left = i;
                    right = j;
                }
            }
        }
        if (left >= 0) {
            cut = branch;
            first = options.edges[left];
            second = options.edges[right];
            auto [v,p] = trace(data,options.mismatch[left],options.mismatch[right]);
            require(score == options.base*data.unit + v, "Trace disagrees with lookup");
            history = move(p);
        }
    }

    void report(const Data& data, const Graph& tree, Cost mst, double seconds) const {
        require(cuts && score <= seed*data.unit && seed <= mst, "Invalid seed bound");
        auto [u,v] = cut;
        Graph g = tree;
        const int n = data.n;
        vector<int> label(g.size()+4,-1);
        for (int i = 0; i < n; ++i) label[i] = i;
        cout << "{\"value\":" << score << ",\"den\":" << data.unit << ",\"mst\":" << mst
             << ",\"retained\":" << n << ",\"seed\":" << seed << ",\"cuts\":" << cuts << ",\"pairs\":" << pairs
             << ",\"seconds\":" << seconds << ",\"history\":\"" << history << "\",\"red\":";
        print_tree(data,g,label,u,v);
        Edge old = remove_branch(g,u,v);
        int anchor = n;
        for (int x : component(g,old.first)) anchor = min(x,anchor);
        require(anchor < n && first != second, "Invalid backbone");
        for (int k = 0; k < 2; ++k) {
            auto [a,b] = k ? second : first;
            int d = int(g.size());
            g.resize(d+2);
            label[d+1] = n+k;
            unlink(g,a,b);
            link(g,a,d);
            link(g,d,b);
            link(g,d,d+1);
        }
        cout << ",\"blue\":[";
        data.print_label(anchor);
        cout << ',';
        print_tree(data,g,label,g[anchor].front(),anchor);
        cout << "]}\n";
    }
};

static void search(const Data& data, int width, int limit, bool all_pairs) {
    auto start = Clock::now();
    auto [tree, mst] = data.seed();
    Lookup lookup(data,width);
    Fitch original(data,tree);
    Answer best;
    for (int x = 0; x < int(tree.size()); ++x) {
        for (int y : tree[x]) {
            if (y < data.n) continue;
            const auto& branch = original.directed(x,y);
            if (data.n - branch.leaves < 3) continue;
            Choices options(data,tree,{x,y},branch);
            best.consider(data,lookup,options,{x,y},all_pairs);
            if (limit && best.cuts >= limit) break;
        }
        if (limit && best.cuts >= limit) break;
    }
    best.report(data,tree,mst,elapsed(start));
}

// The benchmark uses the same edge masks for both scans and compares every score.
// A positive stride selects every stride-th unordered pair in lexicographic order.
static void benchmark(const Data& data, int width, int stride, int repetitions) {
    auto start = Clock::now();
    auto seed = data.seed();
    const Graph& g = seed.first;
    Fitch original(data,g);
    int v = g[0].front();
    Choices options(data,g,{0,v},original.directed(0,v));
    int m = int(options.edges.size());
    double common = elapsed(start);
    start = Clock::now();
    Lookup lut(data,width);
    auto codes = options.pack(lut);
    double prepare = elapsed(start);
    vector<Bytes> bits(m,Bytes(data.length));
    for (int i = 0; i < m; ++i) {
        for (int s = 0; s < data.length; ++s) bits[i][s] = uint8_t(bit(options.mismatch[i],s));
    }
    vector<Edge> test;
    int64_t index = 0;
    for (int i = 0; i < m; ++i) {
        for (int j = i+1; j < m; ++j) {
            if ((index++ % stride) == 0) test.emplace_back(i,j);
        }
    }
    vector<Cost> direct_scores(test.size()), blocked_scores(test.size());
    vector<double> td, tb;
    for (int r = 0; r < repetitions; ++r) {
        for (int phase = 0; phase < 2; ++phase) {
            start = Clock::now();
            if ((r+phase)%2 == 0) {
                for (size_t i = 0; i < test.size(); ++i) {
                    auto [a,b] = test[i];
                    direct_scores[i] = direct(data,bits[a],bits[b]);
                }
                td.push_back(elapsed(start));
            } else {
                for (size_t i = 0; i < test.size(); ++i) {
                    auto [a,b] = test[i];
                    blocked_scores[i] = lut.blocked(codes[a],codes[b]);
                }
                tb.push_back(elapsed(start));
            }
        }
        require(direct_scores == blocked_scores, "Direct and blocked scans disagree");
    }
    auto median = [](vector<double> v) {
        sort(v.begin(),v.end());
        return v[v.size()/2];
    };
    Cost best = *min_element(blocked_scores.begin(), blocked_scores.end());
    cout << "{\"width\":" << width << ",\"pairs\":" << test.size() << ",\"edges\":" << m
         << ",\"direct\":" << median(td) << ",\"blocked\":" << median(tb)
         << ",\"common\":" << common << ",\"prepare\":" << prepare
         << ",\"value\":" << best + options.base*data.unit << "}\n";
}

int main(int argc, char** argv) {
    try {
        ios::sync_with_stdio(false);
        cin.tie(nullptr);
        int width = 0, cuts = 0, stride = 1, repetitions = 0;
        bool all_pairs = false, collapse = false;
        for (int i = 1; i < argc; ++i) {
            string arg = argv[i];
            auto integer = [&] {
                require(i+1 < argc,"Missing argument");
                size_t end = 0;
                string s = argv[++i];
                int v = stoi(s,&end);
                require(end == s.size() && v > 0, "Expected a positive integer");
                return v;
            };
            if (arg == "--width") width = integer();
            else if (arg == "--cuts") cuts = integer();
            else if (arg == "--collapse") collapse = true;
            else if (arg == "--all-pairs") all_pairs = true;
            else if (arg == "--bench") repetitions = integer();
            else if (arg == "--stride") stride = integer();
            else throw runtime_error("Unknown option");
        }
        Data data;
        data.read();
        require(!repetitions || !collapse,"Row collapse applies only to the network search");
        if (collapse) data.collapse();
        if (width == 0) {
            int edges = 2*data.n - 5;
            width = clamp((int(bit_width(unsigned(edges)))-1)/2,1,10);
        }
        require(width <= 10, "The benchmark supports block widths up to 10");
        if (repetitions) {
            require(!cuts && !all_pairs && repetitions%2, "Use an odd repetition count without cut options");
            benchmark(data,width,stride,repetitions);
        } else {
            require(stride == 1,"Stride applies only to the matched scan benchmark");
            search(data,width,cuts,all_pairs);
        }
    } catch (const exception& e) {
        cerr << e.what() << '\n';
        return 2;
    }
}
