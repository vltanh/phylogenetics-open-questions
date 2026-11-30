// Exhaustive finite obstructions used in the eight-taxon lower bound.
// Compile with a C++20 compiler; no external libraries are used.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <utility>
#include <vector>

using Bits = std::uint64_t;
using EdgeMask = std::uint32_t;

struct Tree {
    EdgeMask edges = 0;
    Bits triples = 0;
    Bits large = 0;  // the 63 subsets of seven labels of size 4, 5, or 6
    int max_degree = 0;
    int centroid = -1;
};

struct Universe {
    int n;
    std::vector<std::pair<int,int>> endpoints;
    std::array<std::array<int,8>,8> edge_index{};
    std::vector<int> triples, large;
    std::vector<EdgeMask> induced;
    std::vector<Tree> trees;

    explicit Universe(int order) : n(order), induced(1 << n) {
        for (int i = 0; i < n; ++i)
            for (int j = i+1; j < n; ++j) {
                edge_index[i][j] = edge_index[j][i] = endpoints.size();
                endpoints.emplace_back(i,j);
            }
        for (unsigned s = 1; s < induced.size(); ++s) {
            for (unsigned i = 0; i < endpoints.size(); ++i) {
                auto [a,b] = endpoints[i];
                if ((s & (1u << a)) && (s & (1u << b))) induced[s] |= 1u << i;
            }
            if (std::popcount(s) == 3) triples.push_back(s);
            if (n == 7 && std::popcount(s) >= 4 && s != 127) large.push_back(s);
        }
        assert(triples.size() <= 64 && large.size() <= 64);
        int total = 1;
        for (int i = 0; i < n-2; ++i) total *= n;
        for (int code = 0; code < total; ++code) trees.push_back(decode(code));
    }

    bool connected(EdgeMask edges, unsigned subset) const {
        return std::popcount(edges & induced[subset])+1 == std::popcount(subset);
    }

    // A Prüfer word is decoded by repeatedly removing the least available leaf.
    Tree decode(int code) const {
        std::array<int,8> degree, word{};
        degree.fill(1);
        for (int j = 0; j < n-2; ++j) {
            word[j] = code % n;
            code /= n;
            ++degree[word[j]];
        }
        Tree tree;
        tree.max_degree = *std::max_element(degree.begin(), degree.begin()+n);
        auto add_edge = [&](int a, int b) { tree.edges |= 1u << edge_index[a][b]; };
        for (int j = 0; j < n-2; ++j) {
            int leaf = std::find(degree.begin(),degree.begin()+n,1)-degree.begin();
            add_edge(leaf,word[j]);
            --degree[leaf]; --degree[word[j]];
        }
        int a = std::find(degree.begin(),degree.begin()+n,1)-degree.begin();
        int b = std::find(degree.begin()+a+1,degree.begin()+n,1)-degree.begin();
        add_edge(a,b);
        for (unsigned i = 0; i < triples.size(); ++i)
            if (connected(tree.edges,triples[i])) tree.triples |= Bits{1} << i;
        int common = (1 << n)-1;
        for (unsigned i = 0; i < large.size(); ++i)
            if (connected(tree.edges,large[i])) {
                tree.large |= Bits{1} << i;
                if (std::popcount(unsigned(large[i])) == 4) common &= large[i];
            }
        if (n == 7) {
            assert(std::has_single_bit(unsigned(common)));
            tree.centroid = std::countr_zero(unsigned(common));
        }
        return tree;
    }

    EdgeMask relabel(EdgeMask edges, const std::array<int,8>& perm) const {
        EdgeMask result = 0;
        for (unsigned i = 0; i < endpoints.size(); ++i)
            if (edges & (1u << i)) {
                auto [a,b] = endpoints[i];
                result |= 1u << edge_index[perm[a]][perm[b]];
            }
        return result;
    }
    Bits all_triples() const { return (Bits{1} << triples.size())-1; }
    EdgeMask all_edges() const { return (EdgeMask{1} << endpoints.size())-1; }
};

bool seven_label_obstruction() {
    Universe u(7);
    std::array<std::vector<Tree>,4> choices;
    // Every connected 4-set contains the centroid. To cover all 4-sets the
    // four centroids are distinct; relabel them 0,1,2,3. Only tree i can
    // cover {i,4,5,6}, so its membership here is necessary.
    for (auto t : u.trees)
        if (t.centroid < 4 && u.connected(t.edges,112 | (1 << t.centroid)))
            choices[t.centroid].push_back(t);
    int width = choices[0].size();
    for (auto const& row : choices) assert(int(row.size()) == width);
    int words = (width+63)/64;
    using Row = std::vector<Bits>;
    std::array<std::array<std::vector<Row>,4>,4> compatible;
    for (int a = 0; a < 4; ++a) for (int b = a+1; b < 4; ++b) {
        Bits required = 0;
        for (unsigned i = 0; i < u.large.size(); ++i)
            if ((u.large[i] & 15) == ((1 << a) | (1 << b))) required |= Bits{1} << i;
        compatible[a][b].assign(width,Row(words));
        for (int i = 0; i < width; ++i) for (int j = 0; j < width; ++j)
            if (!(required & ~(choices[a][i].large | choices[b][j].large)))
                compatible[a][b][i][j/64] |= Bits{1} << (j%64);
    }
    std::array<int,8> perm{0,1,2,3,4,5,6,7};
    std::vector<std::array<int,8>> symmetries;
    do {
        if (perm[0] == 0 && perm[1] < 4 && perm[2] < 4 && perm[3] < 4)
            symmetries.push_back(perm);
    } while (std::next_permutation(perm.begin(),perm.begin()+7));
    int seeds = 0;
    long long pair_ok = 0, large_ok = 0;
    for (int a = 0; a < width; ++a) {
        auto A = choices[0][a];
        if (std::any_of(symmetries.begin(),symmetries.end(),[&](auto const& p) {
                return u.relabel(A.edges,p) < A.edges;
            })) continue;
        ++seeds;
        for (int b = 0; b < width; ++b) {
            if (!(compatible[0][1][a][b/64] >> (b%64) & 1)) continue;
            auto B = choices[1][b];
            for (int c = 0; c < width; ++c) {
                if (!((compatible[0][2][a][c/64] & compatible[1][2][b][c/64]) >> (c%64) & 1)) continue;
                auto C = choices[2][c];
                for (int j = 0; j < words; ++j) {
                    Bits mask = compatible[0][3][a][j] & compatible[1][3][b][j] & compatible[2][3][c][j];
                    while (mask) {
                        auto D = choices[3][64*j+std::countr_zero(mask)];
                        mask &= mask-1; ++pair_ok;
                        bool all_large = std::popcount(A.large|B.large|C.large|D.large) == int(u.large.size());
                        if (!all_large) continue;
                        ++large_ok;
                        EdgeMask missing_pairs = u.all_edges() & ~(A.edges|B.edges|C.edges|D.edges);
                        Bits missing_triples = u.all_triples() & ~(A.triples|B.triples|C.triples|D.triples);
                        if (std::popcount(missing_pairs) > 2 || std::popcount(missing_triples) > 1) continue;
                        if (!missing_triples) return false;
                        int triple = u.triples[std::countr_zero(missing_triples)];
                        if (!(missing_pairs & ~u.induced[triple])) return false;
                    }
                }
            }
        }
    }
    std::cout << "Seven labels: " << width << " centred choices per tree, " << seeds
              << " first-tree orbits, " << pair_ok << " compatible tuples, " << large_ok
              << " cover all large subsets. None can be completed by a two-edge forest.\n";
    return true;
}

bool eight_label_obstruction() {
    Universe u(8);
    std::vector<Tree> candidates, doubles;
    std::vector<std::vector<int>> containing(u.triples.size());
    for (auto tree : u.trees) {
        // The other four trees cover at most 48 triples.
        if (tree.max_degree > 4 || std::popcount(tree.triples) < 8) continue;
        int index = candidates.size();
        candidates.push_back(tree);
        if (std::popcount(tree.triples) == 12) doubles.push_back(tree);
        for (unsigned j = 0; j < u.triples.size(); ++j)
            if (tree.triples & (Bits{1} << j)) containing[j].push_back(index);
    }
    std::map<EdgeMask,int> index;
    for (int i = 0; i < int(doubles.size()); ++i) index[doubles[i].edges] = i;
    // Three double-stars are necessary. The first is unique up to relabelling.
    Tree first = doubles.front();
    std::array<int,8> perm{0,1,2,3,4,5,6,7};
    std::vector<std::vector<int>> stabilizer;
    do {
        if (u.relabel(first.edges,perm) != first.edges) continue;
        std::vector<int> image;
        for (auto tree : doubles) image.push_back(index.at(u.relabel(tree.edges,perm)));
        stabilizer.push_back(std::move(image));
    } while (std::next_permutation(perm.begin(),perm.end()));
    int orbits = 0, fourths = 0;
    for (int b = 1; b < int(doubles.size()); ++b) for (int c = b+1; c < int(doubles.size()); ++c) {
        Bits tris = first.triples | doubles[b].triples | doubles[c].triples;
        if (std::popcount(tris) < 32) continue;
        bool canonical = true;
        for (auto const& p : stabilizer) {
            auto images = std::minmax(p[b],p[c]);
            if (std::pair{images.first,images.second} < std::pair{b,c}) { canonical = false; break; }
        }
        if (!canonical) continue;
        ++orbits;
        EdgeMask edges = first.edges | doubles[b].edges | doubles[c].edges;
        for (auto fourth : candidates) {
            Bits missing = u.all_triples() & ~(tris | fourth.triples);
            if (std::popcount(missing) > 12) continue;
            ++fourths;
            assert(missing); // four trees can account for only 48 triples
            for (int index : containing[std::countr_zero(missing)]) {
                auto fifth = candidates[index];
                if (!(missing & ~fifth.triples) && (edges|fourth.edges|fifth.edges) == u.all_edges())
                    return false;
            }
        }
    }
    std::cout << "Eight labels: " << candidates.size() << " candidate trees, " << doubles.size()
              << " double-stars, " << stabilizer.size() << " symmetries, " << orbits
              << " triple orbits, " << fourths << " possible fourth trees. No fifth covers every pair and triple.\n";
    return true;
}

int main() {
    if (!seven_label_obstruction() || !eight_label_obstruction()) {
        std::cerr << "A counterexample to a finite obstruction was found.\n";
        return EXIT_FAILURE;
    }
}
