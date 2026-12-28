#pragma once

#include <algorithm>
#include <cstdint>
#include <deque>
#include <future>
#include <set>
#include <string>
#include <limits>
#include <stdexcept>
#include <tuple>
#include <utility>
#include <vector>

namespace rspr {
using Cost = std::int64_t;
constexpr int absent = -1;

struct Node {
    int taxon = absent;
    int left = absent;
    int right = absent;
    int parent = absent;

    bool leaf() const { return left == absent; }
};

struct Tree {
    std::vector<Node> nodes;
    int root = absent;

    int leaf(int taxon) {
        nodes.push_back(Node{taxon});
        return static_cast<int>(nodes.size()) - 1;
    }

    int fork(int left, int right) {
        int parent = static_cast<int>(nodes.size());
        nodes.push_back(Node{absent, left, right, absent});
        nodes.at(left).parent = parent;
        nodes.at(right).parent = parent;
        return parent;
    }

    int sibling(int child) const {
        auto p = nodes.at(nodes.at(child).parent);
        return p.left == child ? p.right : p.left;
    }

    void replace_child(int parent, int old_child, int new_child) {
        if (parent == absent) {
            root = new_child;
        } else if (nodes[parent].left == old_child) {
            nodes[parent].left = new_child;
        } else {
            nodes[parent].right = new_child;
        }
        nodes[new_child].parent = parent;
    }

    // Inputs are a non-root prune vertex and a vertex of its suppressed backbone.
    void regraft(int prune, int target) {
        int joint = nodes[prune].parent;
        int relative = sibling(prune);
        replace_child(nodes[joint].parent, joint, relative);
        replace_child(nodes[target].parent, target, joint);
        nodes[joint].left = prune;
        nodes[joint].right = target;
        nodes[prune].parent = joint;
        nodes[target].parent = joint;
    }
};

struct Family {
    Tree tree;   // Input nodes are visited in child-before-parent order.
    Cost weight;
};

struct Lca {
    const Tree& tree;
    std::vector<int> first, last, depth, leaves, logs;
    std::vector<std::vector<int>> table;

    explicit Lca(const Tree& tree) : tree(tree), first(tree.nodes.size()),
        last(tree.nodes.size()), depth(tree.nodes.size()), leaves(tree.nodes.size(), absent) {
        std::vector<int> euler;
        visit(tree.root, 0, euler);
        logs.resize(euler.size() + 1);
        for (std::size_t i = 2; i < logs.size(); ++i) {
            logs[i] = 1 + logs[i / 2];
        }
        table.push_back(std::move(euler));
        const auto length = table.front().size();
        for (std::size_t len = 2; len <= length; len *= 2) {
            const auto& row = table.back();
            std::vector<int> next(length - len + 1);
            for (std::size_t i = 0; i < next.size(); ++i) {
                next[i] = shallower(row[i], row[i + len / 2]);
            }
            table.push_back(std::move(next));
        }
    }

    int query(int a, int b) const {
        if (a == absent || b == absent) {
            return a == absent ? b : a;
        }
        int i = first[a], j = first[b];
        if (j < i) {
            std::swap(i, j);
        }
        const auto k = logs[j - i + 1];
        return shallower(table[k][i], table[k][j - (1 << k) + 1]);
    }

    bool contains(int root, int vertex) const {
        return first[root] <= first[vertex] && first[vertex] <= last[root];
    }

private:
    int shallower(int a, int b) const {
        return depth[a] <= depth[b] ? a : b;
    }

    void visit(int node, int d, std::vector<int>& tour) {
        const auto& data = tree.nodes[node];
        first[node] = static_cast<int>(tour.size());
        depth[node] = d;
        tour.push_back(node);
        if (data.leaf()) {
            leaves.at(data.taxon) = node;
        } else {
            visit(data.left, d + 1, tour);
            tour.push_back(node);
            visit(data.right, d + 1, tour);
            tour.push_back(node);
        }
        last[node] = static_cast<int>(tour.size()) - 1;
    }
};

struct Backbone {
    const Tree& tree;
    int joint, sibling;
    std::vector<int> targets, begin, end;

    Backbone(const Tree& tree, int prune) : tree(tree), joint(tree.nodes[prune].parent),
        sibling(tree.sibling(prune)), begin(tree.nodes.size()), end(tree.nodes.size()) {
        visit(skip_joint(tree.root));
    }

    int skip_joint(int node) const { return node == joint ? sibling : node; }

private:
    void visit(int node) {
        begin[node] = static_cast<int>(targets.size());
        targets.push_back(node);
        if (!tree.nodes[node].leaf()) {
            visit(skip_joint(tree.nodes[node].left));
            visit(skip_joint(tree.nodes[node].right));
        }
        end[node] = static_cast<int>(targets.size());
    }
};

struct Move {
    Cost score = std::numeric_limits<Cost>::max();
    int prune = std::numeric_limits<int>::max();
    int target = std::numeric_limits<int>::max();

    bool operator<(const Move& other) const {
        return std::tie(score, prune, target) < std::tie(other.score, other.prune, other.target);
    }
    bool operator==(const Move& other) const {
        return std::tie(score, prune, target) == std::tie(other.score, other.prune, other.target);
    }
};

inline Cost direct_score(const Tree& species, const std::vector<Family>& families) {
    Lca lca(species);
    Cost score = 0;
    for (const auto& family : families) {
        const auto& nodes = family.tree.nodes;
        std::vector<int> mapped(nodes.size());
        for (std::size_t i = 0; i < nodes.size(); ++i) {
            auto node = nodes[i];
            if (node.leaf()) {
                mapped[i] = lca.leaves.at(node.taxon);
                continue;
            }
            int a = mapped[node.left], b = mapped[node.right];
            mapped[i] = lca.query(a, b);
            if (mapped[i] == a || mapped[i] == b) {
                score += family.weight;
            }
        }
    }
    return score;
}

inline std::vector<Move> regraft_row(const Tree& species, const Lca& lca,
                                     const std::vector<Family>& families, int prune) {
    Backbone backbone(species, prune);
    std::vector<Cost> difference(backbone.targets.size() + 1);
    Cost constant = 0;
    auto add_subtree = [&](int root, int skip_root, Cost weight) {
        difference[backbone.begin[root] + skip_root] += weight;
        difference[backbone.end[root]] -= weight;
    };

    struct Mapping { int inside = absent; int outside = absent; };
    std::vector<Mapping> mapping;
    for (const auto& family : families) {
        if (family.weight == 0) {
            continue;
        }
        const auto& nodes = family.tree.nodes;
        mapping.resize(nodes.size());
        for (std::size_t i = 0; i < nodes.size(); ++i) {
            auto node = nodes[i];
            if (node.leaf()) {
                int mapped = lca.leaves.at(node.taxon);
                mapping[i] = lca.contains(prune, mapped) ? Mapping{mapped, absent}
                                                         : Mapping{absent, mapped};
                continue;
            }
            auto left = mapping[node.left], right = mapping[node.right];
            auto& parent = mapping[i];
            parent = {lca.query(left.inside, right.inside),
                      lca.query(left.outside, right.outside)};
            if (parent.inside == absent) {
                if (parent.outside == left.outside || parent.outside == right.outside) {
                    constant += family.weight;
                }
            } else if (parent.outside == absent) {
                if (parent.inside == left.inside || parent.inside == right.inside) {
                    constant += family.weight;
                }
            } else if (left.inside != absent && right.inside != absent) {
                constant += family.weight;
            } else {
                // The left child has inside leaves. The right child is outside-only.
                if (left.inside == absent) {
                    std::swap(left, right);
                }
                if (left.outside == absent) {
                    add_subtree(right.outside, 1, family.weight);
                } else {
                    int c = parent.outside;
                    constant += family.weight;
                    if (c != left.outside && c != right.outside) {
                        int below = backbone.skip_joint(species.nodes[c].left);
                        if (!lca.contains(below, left.outside)) {
                            below = backbone.skip_joint(species.nodes[c].right);
                        }
                        add_subtree(below, 0, -family.weight);
                    }
                }
            }
        }
    }
    std::vector<Move> row;
    row.reserve(backbone.targets.size());
    Cost active = constant;
    for (std::size_t i = 0; i < backbone.targets.size(); ++i) {
        active += difference[i];
        row.push_back({active, prune, backbone.targets[i]});
    }
    return row;
}

struct Neighborhood {
    Move best;
    std::vector<Move> tied;

    void observe(Move move, bool keep_ties) {
        if (keep_ties && move.score <= best.score) {
            if (move.score < best.score) {
                tied.clear();
            }
            tied.push_back(move);
        }
        best = std::min(best, move);
    }

    void merge(Neighborhood other) {
        if (other.best.score < best.score) {
            *this = std::move(other);
        } else if (other.best.score == best.score) {
            best = std::min(best, other.best);
            tied.insert(tied.end(), other.tied.begin(), other.tied.end());
        }
    }
};

inline Neighborhood neighborhood(const Tree& species, const std::vector<Family>& families,
                                  int workers, bool keep_ties) {
    if (workers < 1) {
        throw std::invalid_argument("worker count must be positive");
    }
    if (species.nodes.size() < 3) {
        return {};
    }
    Lca lca(species);
    const int size = static_cast<int>(species.nodes.size());
    workers = std::min(workers, size - 1);
    auto scan = [&](int worker) {
        Neighborhood result;
        for (int prune = worker; prune < size; prune += workers) {
            if (prune == species.root) {
                continue;
            }
            const auto row = regraft_row(species, lca, families, prune);
            for (auto move : row) {
                result.observe(move, keep_ties);
            }
        }
        return result;
    };
    std::vector<std::future<Neighborhood>> jobs;
    for (int worker = 1; worker < workers; ++worker) {
        jobs.push_back(std::async(std::launch::async, scan, worker));
    }
    auto result = scan(0);
    for (auto& job : jobs) {
        result.merge(job.get());
    }
    if (keep_ties) {
        // Two stable bucket passes restore global tie order in linear work.
        std::vector<std::vector<Move>> by_target(size), by_prune(size);
        for (auto move : result.tied) {
            by_target[move.target].push_back(move);
        }
        for (const auto& bucket : by_target) {
            for (auto move : bucket) {
                by_prune[move.prune].push_back(move);
            }
        }
        result.tied.clear();
        for (const auto& bucket : by_prune) {
            result.tied.insert(result.tied.end(), bucket.begin(), bucket.end());
        }
    }
    return result;
}

inline Move best_move(const Tree& species, const std::vector<Family>& families, int workers) {
    return neighborhood(species, families, workers, false).best;
}

inline std::string topology_key(const Tree& tree, int node) {
    const auto v = tree.nodes[node];
    if (v.leaf()) {
        return std::to_string(v.taxon);
    }
    auto a = topology_key(tree, v.left), b = topology_key(tree, v.right);
    if (b < a) {
        std::swap(a, b);
    }
    return "(" + a + "," + b + ")";
}

struct PlateauResult {
    std::size_t improvements = 0;
    std::size_t visited = 0;
    bool final_plateau_truncated = false;
};

inline PlateauResult plateau_descent(Tree& species, const std::vector<Family>& families,
                                    int workers, std::size_t plateau_limit) {
    if (plateau_limit == 0) {
        throw std::invalid_argument("plateau limit must be positive");
    }
    PlateauResult summary;
    Cost incumbent = direct_score(species, families);
    while (true) {
        std::set<std::string> seen{topology_key(species, species.root)};
        std::deque<Tree> pending{species};
        bool truncated = false, advanced = false;
        while (!pending.empty()) {
            Tree current = std::move(pending.front());
            pending.pop_front();
            ++summary.visited;
            auto sweep = neighborhood(current, families, workers, true);
            if (sweep.best.score < incumbent) {
                current.regraft(sweep.best.prune, sweep.best.target);
                species = std::move(current);
                incumbent = sweep.best.score;
                ++summary.improvements;
                advanced = true;
                break;
            }
            for (auto move : sweep.tied) {
                Tree candidate = current;
                candidate.regraft(move.prune, move.target);
                auto key = topology_key(candidate, candidate.root);
                if (seen.find(key) == seen.end()) {
                    if (seen.size() == plateau_limit) {
                        truncated = true;
                    } else {
                        seen.insert(std::move(key));
                        pending.push_back(std::move(candidate));
                    }
                }
            }
        }
        if (!advanced) {
            summary.final_plateau_truncated = truncated;
            return summary;
        }
    }
}

inline std::vector<Move> descend(Tree& species, const std::vector<Family>& families,
                                int workers) {
    std::vector<Move> trace;
    auto incumbent = direct_score(species, families);
    while (true) {
        auto move = best_move(species, families, workers);
        if (move.score >= incumbent) {
            return trace;
        }
        species.regraft(move.prune, move.target);
        incumbent = move.score;
        trace.push_back(move);
    }
}
}  // namespace rspr
