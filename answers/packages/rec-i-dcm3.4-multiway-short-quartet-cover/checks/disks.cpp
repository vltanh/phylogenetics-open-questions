#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <string_view>
#include <tuple>
#include <vector>

using Length = std::uint64_t;

struct Arc {
    int target;
    Length length;
};

struct Neighbors {
    std::array<Arc, 3> arcs{};
    int size = 0;

    void add(int neighbor, Length length) {
        if (size == 3) {
            throw std::invalid_argument("Guide tree degree exceeds three");
        }
        arcs[size++] = {neighbor, length};
    }
};

struct Nearest {
    Length distance = 0;
    int leaf = -1;

    void consider(Nearest candidate, Length edge_length = 0) {
        if (candidate.leaf < 0) {
            return;
        }
        candidate.distance += edge_length;
        if (leaf < 0 ||
            std::tie(candidate.distance, candidate.leaf) < std::tie(distance, leaf)) {
            *this = candidate;
        }
    }
};

struct Bag {
    std::array<int, 4> leaves{};
    int size = 0;

    bool has(int taxon) const {
        return std::find(leaves.begin(), leaves.begin() + size, taxon) != leaves.begin() + size;
    }

    void add(int taxon) {
        if (!has(taxon)) {
            if (size == 4) {
                throw std::logic_error("Representative bag exceeds four taxa");
            }
            leaves[size++] = taxon;
        }
    }
};

int overlap(const Bag& left, const Bag& right) {
    int shared = 0;
    for (int i = 0; i < left.size; ++i) {
        shared += right.has(left.leaves[i]);
    }
    return shared;
}

struct BagTree {
    std::vector<Bag> bags;
    std::vector<int> parent;
    std::vector<int> preorder;
    int taxa = 0;
};

BagTree read_bag_tree(int n) {
    if (n < 6 || n > std::numeric_limits<int>::max() / 2) {
        throw std::invalid_argument("Expected a binary tree with at least four leaves");
    }

    std::vector<Neighbors> adj(n);
    Length total_length = 0;
    for (int i = 1; i < n; ++i) {
        int u, v;
        std::string length;
        if (!(std::cin >> u >> v >> length) || u < 0 || u >= n || v < 0 || v >= n || u == v) {
            throw std::invalid_argument("Invalid weighted edge");
        }
        std::string_view digits(length);
        if (digits.front() == '+' || digits.front() == '-') {
            digits.remove_prefix(1);
        }
        Length weight = 0;
        const auto result = std::from_chars(digits.data(), digits.data() + digits.size(), weight);
        if (result.ec != std::errc{} || result.ptr != digits.data() + digits.size()
            || (length.front() == '-' && weight != 0)) {
            throw std::invalid_argument("Expected a nonnegative uint64_t edge length");
        }
        if (weight > std::numeric_limits<Length>::max() - total_length) {
            throw std::invalid_argument("Total guide length exceeds uint64_t");
        }
        total_length += weight;
        adj[u].add(v, weight);
        adj[v].add(u, weight);
    }

    std::cin >> std::ws;
    if (!std::cin.eof()) {
        throw std::invalid_argument("Expected exactly the declared tree edges");
    }

    int root = -1;
    int leaf_count = 0;
    for (int i = 0; i < n; ++i) {
        if (adj[i].size == 1) {
            if (root < 0) {
                root = i;
            }
            ++leaf_count;
        } else if (adj[i].size != 3) {
            throw std::invalid_argument("Every guide vertex must have degree one or three");
        }
    }
    if (leaf_count < 4) {
        throw std::invalid_argument("At least four guide leaves are required");
    }

    std::vector<int> original_order{root};
    original_order.reserve(n);
    std::vector<int> original_parent(n, -1);
    original_parent[root] = root;
    for (std::size_t k = 0; k < original_order.size(); ++k) {
        int u = original_order[k];
        for (int j = 0; j < adj[u].size; ++j) {
            int v = adj[u].arcs[j].target;
            if (v == original_parent[u]) {
                continue;
            }
            if (original_parent[v] >= 0) {
                throw std::invalid_argument("Guide must be a tree");
            }
            original_parent[v] = u;
            original_order.push_back(v);
        }
    }
    if (original_order.size() != static_cast<std::size_t>(n)) {
        throw std::invalid_argument("Disconnected guide");
    }

    std::vector<Nearest> below(n), above(n);
    for (auto it = original_order.rbegin(); it != original_order.rend(); ++it) {
        int u = *it;
        if (adj[u].size == 1) {
            below[u] = {0, u};
        }
        for (int j = 0; j < adj[u].size; ++j) {
            auto [v, weight] = adj[u].arcs[j];
            if (v != original_parent[u]) {
                below[u].consider(below[v], weight);
            }
        }
    }

    BagTree tree;
    tree.taxa = leaf_count;
    tree.bags.resize(n);
    tree.bags.reserve(n + leaf_count - 3);
    tree.parent.resize(n, -1);
    tree.parent.reserve(n + leaf_count - 3);
    tree.preorder.reserve(n + leaf_count - 3);
    for (int u : original_order) {
        if (adj[u].size == 1) {
            tree.bags[u].add(u);
        }

        std::array<Nearest, 3> directional;
        for (int j = 0; j < adj[u].size; ++j) {
            auto [v, weight] = adj[u].arcs[j];
            if (v == original_parent[u]) {
                directional[j] = above[u];
            } else {
                directional[j].consider(below[v], weight);
            }
            if (adj[u].size == 3) {
                tree.bags[u].add(directional[j].leaf);
            }
        }
        for (int j = 0; j < adj[u].size; ++j) {
            auto [v, weight] = adj[u].arcs[j];
            if (v == original_parent[u]) {
                continue;
            }
            Nearest outside;
            if (adj[u].size == 1) {
                outside = {0, u};
            }
            for (int k = 0; k < adj[u].size; ++k) {
                if (k != j) {
                    outside.consider(directional[k]);
                }
            }
            above[v].consider(outside, weight);
        }

        if (u == root) {
            tree.parent[u] = u;
        } else {
            int p = original_parent[u];
            if (adj[p].size == 3 && adj[u].size == 3) {
                int middle = static_cast<int>(tree.bags.size());
                Bag bag = tree.bags[p];
                for (int j = 0; j < tree.bags[u].size; ++j) {
                    bag.add(tree.bags[u].leaves[j]);
                }
                tree.bags.push_back(bag);
                tree.parent.push_back(p);
                tree.parent[u] = middle;
                tree.preorder.push_back(middle);
            } else {
                tree.parent[u] = p;
            }
        }
        tree.preorder.push_back(u);
    }
    return tree;
}

struct Children {
    std::array<int, 2> ids{};
    int size = 0;
};

std::vector<bool> optimal_cuts(const BagTree& tree, int cap) {
    std::vector<Children> children(tree.bags.size());
    int root = tree.preorder.front();
    for (int v : tree.preorder) {
        if (v != root) {
            auto& children_of_parent = children[tree.parent[v]];
            children_of_parent.ids[children_of_parent.size++] = v;
        }
    }

    std::vector<bool> cut(tree.bags.size(), false);
    std::vector<int> open(tree.bags.size(), 0);
    for (auto it = tree.preorder.rbegin(); it != tree.preorder.rend(); ++it) {
        int u = *it;
        const auto& children_of_u = children[u];
        std::array<std::pair<int, int>, 2> growth{};
        std::int64_t size = tree.bags[u].size;
        for (int i = 0; i < children_of_u.size; ++i) {
            int v = children_of_u.ids[i];
            growth[i] = {open[v] - overlap(tree.bags[u], tree.bags[v]), v};
            size += growth[i].first;
        }
        if (children_of_u.size == 2 && growth[1] > growth[0]) {
            std::swap(growth[0], growth[1]);
        }
        for (int i = 0; i < children_of_u.size && size > cap; ++i) {
            auto [removed, v] = growth[i];
            cut[v] = true;
            size -= removed;
        }
        open[u] = static_cast<int>(size);
    }
    return cut;
}

void write_disks(const BagTree& tree, const std::vector<bool>& cut, bool summary_only) {
    int root = tree.preorder.front();
    std::vector<int> disk(tree.bags.size());
    std::vector<int> tops;
    std::vector<int> sizes;
    std::vector<std::vector<int>> members;
    std::uint64_t total = 0, cut_overlap = 0;
    for (int u : tree.preorder) {
        int p = tree.parent[u];
        bool new_disk = (u == root || cut[u]);
        if (new_disk) {
            disk[u] = static_cast<int>(sizes.size());
            sizes.push_back(0);
            tops.push_back(u);
            if (!summary_only) {
                members.emplace_back();
            }
            if (u != root) {
                cut_overlap += overlap(tree.bags[u], tree.bags[p]);
            }
        } else {
            disk[u] = disk[p];
        }
        int id = disk[u];
        for (int i = 0; i < tree.bags[u].size; ++i) {
            int leaf = tree.bags[u].leaves[i];
            if (new_disk || !tree.bags[p].has(leaf)) {
                ++sizes[id];
                ++total;
                if (!summary_only) {
                    members[id].push_back(leaf);
                }
            }
        }
    }

    std::cout << "S " << tree.taxa << ' ' << sizes.size() << ' '
              << *std::max_element(sizes.begin(), sizes.end()) << ' '
              << total << ' ' << cut_overlap << '\n';
    if (summary_only) {
        return;
    }
    for (std::size_t i = 0; i < sizes.size(); ++i) {
        std::cout << "D " << tops[i];
        for (int taxon : members[i]) {
            std::cout << ' ' << taxon;
        }
        std::cout << '\n';
    }
    for (int v : tree.preorder) {
        if (cut[v]) {
            std::cout << "C " << tree.parent[v] << ' ' << v << '\n';
        }
    }
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    try {
        bool summary = argc == 2 && std::string_view(argv[1]) == "--summary";
        if (argc != 1 && !summary) {
            throw std::invalid_argument("Usage: disks [--summary]");
        }
        int vertices, cap;
        if (!(std::cin >> vertices >> cap) || cap < 4) {
            throw std::invalid_argument("Expected vertex count and a disk cap of at least four");
        }
        auto tree = read_bag_tree(vertices);
        auto cuts = optimal_cuts(tree, cap);
        write_disks(tree, cuts, summary);
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
