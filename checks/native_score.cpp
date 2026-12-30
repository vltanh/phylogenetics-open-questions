// Test-only harness for the pinned ASTER objective classes, with true roots and tags.
#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <stdexcept>
#include <vector>

using score_t = long long;
#include "multitree.hpp"

using Labels = std::bitset<6>;

struct Tree {
    Labels labels;
    int token;
    int small = -1, large = -1;
};

int read_tree(std::vector<Tree>& trees) {
    int token;
    if (!(std::cin >> token)) throw std::runtime_error("incomplete rooted tree");
    if (0 <= token && token < 6) {
        trees.push_back({Labels(1U << token), token});
    } else {
        if (token != -1 && token != -2) throw std::runtime_error("invalid tree token");
        int i = read_tree(trees);
        int j = read_tree(trees);
        if (trees[i].labels.count() > trees[j].labels.count()) std::swap(i, j);
        trees.push_back({trees[i].labels | trees[j].labels, token, i, j});
    }
    return int(trees.size())-1;
}

// ASTER's buildTree inserts all small-child leaves before the large child.
// This also determines the order of the per-species update lists.
int build(TripartitionInitializer& init, const std::vector<Tree>& trees, int i) {
    const Tree& t = trees[i];
    int u = init.nodes[0].size();
    init.nodes[0].emplace_back();
    if (t.token >= 0) {
        init.leafParent[0][t.token].push_back(u);
        return u;
    }
    int left = build(init, trees, t.small);
    int right = build(init, trees, t.large);
    auto& node = init.nodes[0][u];
    node.small = left;
    node.large = right;
    init.nodes[0][left].up = u;
    init.nodes[0][right].up = u;
    node.dup = (t.token == -2);
    if (!node.dup && (trees[t.small].labels & trees[t.large].labels).any())
        throw std::runtime_error("repeated species at speciation");
    if (node.dup) {
        const Labels extra = t.labels & ~trees[t.large].labels;
        for (int s = 0; s < 6; ++s) {
            if (extra[s]) init.leafParent[0][s].push_back(u);
        }
    }
    return u;
}

int main() {
    const std::array<std::array<int, 4>, 6> tripartitions = {{
        {{0,1,2,2}}, {{0,0,1,2}}, {{0,2,1,2}},
        {{0,1,0,2}}, {{0,2,2,1}}, {{0,1,2,0}}
    }};
    int n;
    if (!(std::cin >> n)) return 1;
    for (int i = 0; i < n; ++i) {
        TripartitionInitializer init;
        init.nodes.resize(1);
        init.leafParent.resize(1);
        init.leafParent[0].resize(6);
        std::vector<Tree> trees;
        int root = read_tree(trees);
        build(init, trees, root);
        // Only the focal species receive colors. The other leaves affect the tags.
        Quadrupartition quad(init);
        for (int species = 0; species < 4; ++species) quad.update(species, species);
        auto support = quad.score();
        Tripartition q(init);
        for (int j = 0; j < 3; ++j) {
            score_t score = 0;
            for (int side = 0; side < 2; ++side) {
                for (int species = 0; species < 4; ++species) {
                    q.update(tripartitions[2*j+side][species], species);
                }
                score += q.score();
            }
            if (score != support[j]) return 2;
            std::cout << score << (j == 2 ? '\n' : ' ');
        }
    }
}
