#include "rspr.hpp"

#include <algorithm>
#include <iostream>
#include <set>
#include <random>
#include <string>

namespace {
using namespace rspr;


Tree star3() {
    Tree tree;
    int a = tree.leaf(0), b = tree.leaf(1), c = tree.leaf(2);
    int clade = tree.fork(a, b);
    tree.root = tree.fork(clade, c);
    return tree;
}

std::vector<Tree> all_trees(int num_taxa) {
    Tree base;
    auto a = base.leaf(0), b = base.leaf(1);
    base.root = base.fork(a, b);
    std::vector<Tree> level{base};
    for (int taxon = 2; taxon < num_taxa; ++taxon) {
        std::vector<Tree> next;
        for (const auto& previous : level) {
            const auto size = static_cast<int>(previous.nodes.size());
            for (int target = 0; target < size; ++target) {
                auto tree = previous;
                int parent = tree.nodes[target].parent;
                int leaf = tree.leaf(taxon);
                int joint = tree.fork(leaf, target);
                tree.replace_child(parent, target, joint);
                next.push_back(std::move(tree));
            }
        }
        level = std::move(next);
    }
    return level;
}

Family random_family(std::mt19937& rng, int taxa, int size, Cost weight) {
    Tree tree;
    std::vector<int> choices;
    for (int i = 0; i < size; ++i) {
        choices.push_back(tree.leaf(static_cast<int>(rng() % static_cast<unsigned>(taxa))));
    }
    while (choices.size() > 1) {
        std::shuffle(choices.begin(), choices.end(), rng);
        int left = choices.back();
        choices.pop_back();
        int right = choices.back();
        choices.pop_back();
        choices.push_back(tree.fork(left, right));
    }
    tree.root = choices.front();
    return {std::move(tree), weight};
}

void check(bool ok, const char* message) {
    if (!ok) {
        throw std::runtime_error(message);
    }
}

Cost naive_cost(const Tree& species, const std::vector<Family>& families) {
    Cost score = 0;
    std::vector<int> leaves(species.nodes.size(), absent);
    for (std::size_t k = 0; k < species.nodes.size(); ++k) {
        if (species.nodes[k].leaf()) {
            leaves.at(species.nodes[k].taxon) = static_cast<int>(k);
        }
    }
    for (const auto& gene : families) {
        std::vector<int> maps(gene.tree.nodes.size());
        for (std::size_t i = 0; i < maps.size(); ++i) {
            const auto node = gene.tree.nodes[i];
            if (node.leaf()) {
                maps[i] = leaves.at(node.taxon);
                continue;
            }
            std::set<int> ancestors;
            for (int p = maps[node.left]; p != absent; p = species.nodes[p].parent) {
                ancestors.insert(p);
            }
            int p = maps[node.right];
            while (ancestors.count(p) == 0) {
                p = species.nodes[p].parent;
            }
            maps[i] = p;
            if (p == maps[node.left] || p == maps[node.right]) {
                score += gene.weight;
            }
        }
    }
    return score;
}

std::string restrict_key(const Tree& tree, int node, unsigned kept) {
    const auto x = tree.nodes[node];
    if (x.leaf()) {
        return (kept & (1U << x.taxon)) ? std::to_string(x.taxon) : "";
    }
    auto a = restrict_key(tree, x.left, kept), b = restrict_key(tree, x.right, kept);
    if (a.empty() || b.empty()) {
        return a + b;
    }
    if (b < a) {
        std::swap(a, b);
    }
    return "(" + a + "," + b + ")";
}

unsigned clade_mask(const Tree& tree, int node, std::set<unsigned>& masks) {
    const auto x = tree.nodes[node];
    unsigned mask = x.leaf() ? 1U << x.taxon
        : clade_mask(tree, x.left, masks) | clade_mask(tree, x.right, masks);
    masks.insert(mask);
    return mask;
}

void verify_neighborhood_sets(const std::vector<Tree>& species_trees) {
    std::vector<std::set<unsigned>> clades(species_trees.size());
    constexpr unsigned full = 31U;
    for (std::size_t i = 0; i < species_trees.size(); ++i) {
        clade_mask(species_trees[i], species_trees[i].root, clades[i]);
    }
    for (std::size_t i = 0; i < species_trees.size(); ++i) {
        const auto& t = species_trees[i];
        Lca lca(t);
        std::set<std::string> moves;
        for (int p = 0; p < static_cast<int>(t.nodes.size()); ++p) {
            if (p != t.root) {
                for (auto move : regraft_row(t, lca, {}, p)) {
                    auto u = t;
                    u.regraft(move.prune, move.target);
                    moves.insert(topology_key(u, u.root));
                }
            }
        }
        for (std::size_t j = 0; j < species_trees.size(); ++j) {
            const auto& u = species_trees[j];
            bool move_is_possible = false;
            for (auto clade : clades[i]) {
                if (clade != full && clades[j].count(clade) &&
                    restrict_key(t, t.root, clade) == restrict_key(u, u.root, clade) &&
                    restrict_key(t, t.root, full ^ clade) == restrict_key(u, u.root, full ^ clade)) {
                    move_is_possible = true;
                    break;
                }
            }
            check(move_is_possible == (moves.count(topology_key(u, u.root)) != 0),
                  "rooted SPR candidate set disagrees with common-pruned-clade test");
        }
    }
}

Tree quartet(int a, int b, int c, int d) {
    Tree tree;
    int left = tree.fork(tree.leaf(a), tree.leaf(b));
    int right = tree.fork(tree.leaf(c), tree.leaf(d));
    tree.root = tree.fork(left, right);
    return tree;
}

void verify_plateau() {
    Tree seed = quartet(0, 1, 2, 3);
    auto truth = quartet(0, 2, 1, 3);
    const std::vector<Family> families{{truth, 2}};
    auto strict = seed;
    check(descend(strict, families, 3).empty(), "fixture must trap strict descent");
    check(direct_score(strict, families) == 2, "expected initial score 2");
    auto limited = seed;
    auto l = plateau_descent(limited, families, 3, 1);
    check(l.improvements == 0 && l.visited == 1 && l.final_plateau_truncated,
          "cap one must report truncation");
    for (int workers : {1, 2, 3, 8}) {
        auto current = seed;
        const auto result = plateau_descent(current, families, workers, 500);
        check(result.improvements == 1 && result.visited == 3 && !result.final_plateau_truncated,
              "bounded FIFO failed to traverse the two-edit plateau fixture");
        check(topology_key(current, current.root) == topology_key(truth, truth.root),
              "plateau traversal depends on worker count");
    }
}

std::size_t check_rows(const Tree& tree, const std::vector<Family>& families, Move& oracle) {
    const Lca lca(tree);
    std::size_t tested = 0;
    for (int p = 0; p < static_cast<int>(tree.nodes.size()); ++p) {
        if (p == tree.root) {
            continue;
        }
        const auto row = regraft_row(tree, lca, families, p);
        const int original = tree.sibling(p);
        bool found_original = false;
        for (auto move : row) {
            Tree moved = tree;
            moved.regraft(p, move.target);
            check(move.score == naive_cost(moved, families), "range scoring disagrees with reconciliation");
            if (move.target == original) {
                check(topology_key(tree, tree.root) == topology_key(moved, moved.root), "restore move changed topology");
                found_original = true;
            }
            oracle = std::min(oracle, move);
            ++tested;
        }
        check(found_original, "missing restore regraft");
    }
    return tested;
}

void check_moves() {
    Tree species = star3();
    Tree repeated;
    int a = repeated.leaf(0), b = repeated.leaf(0), c = repeated.leaf(2);
    const int copies = repeated.fork(a, b);
    repeated.root = repeated.fork(copies, c);
    check(direct_score(species, {{repeated, 7}, {species, 11}}) == 7,
          "direct duplication count for sibling copies is incorrect");
    std::mt19937 rng(194195);
    auto species_trees = all_trees(5);
    check(species_trees.size() == 105, "expected 105 rooted trees");
    verify_neighborhood_sets(species_trees);
    verify_plateau();
    std::cout << "matched all 11025 rooted neighborhood decisions and the two-edit plateau fixture\n";
    std::size_t total = 0, profile_comparisons = 0;
    for (const auto& tree : species_trees) {
        std::vector<Family> families;
        for (int k = 0; k < 20; ++k) {
            families.push_back(random_family(rng, 5, 1 + k % 9, k % 5));
        }
        Move oracle;
        total += check_rows(tree, families, oracle);
        for (int workers : {1, 2, 3, 8, 16}) {
            check(best_move(tree, families, workers) == oracle, "parallel reducer disagrees with oracle");
            ++profile_comparisons;
        }
        auto serial_tree = tree;
        auto serial_trace = descend(serial_tree, families, 1);
        auto parallel_tree = tree;
        check(descend(parallel_tree, families, 3) == serial_trace, "different worker counts changed trace");
        check(topology_key(parallel_tree, parallel_tree.root) == topology_key(serial_tree, serial_tree.root),
              "different worker counts changed final topology");
    }
    // Check the closed-form interval kernel against pure-family oracles as well.
    for (int k = 1; k <= 30; ++k) {
        const auto& tree = species_trees[k];
        Move oracle;
        total += check_rows(tree, {random_family(rng, 5, 2 + k % 8, 1)}, oracle);
    }
    std::cout << "matched " << total << " complete reconciliation scores\n";
    std::cout << "matched " << profile_comparisons << " worker-count comparisons and 105 full traces\n";
}
}  // namespace

int main() {
    try {
        check_moves();
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
