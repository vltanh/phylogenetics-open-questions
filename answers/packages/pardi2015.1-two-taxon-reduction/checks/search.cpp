// Exact bounded search of two-taxon networks with edge-length sets {1}, {2}, and {1,2}.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using Edge = std::pair<int, int>;
using Path = std::vector<int>;

struct WeightedPair {
    Path edges;
    std::vector<int> arm;
};

struct Witness {
    int vertices;
    std::uint64_t edge_mask;
    int assignment;
    bool nelp;
};

void totals(const Path& path, const std::vector<int>& lengths,
            std::size_t i, int sum, std::vector<int>& result) {
    if (i == path.size()) {
        result.push_back(sum);
        return;
    }
    for (int length : {1, 2}) {
        if (lengths[path[i]] & length) {
            totals(path, lengths, i + 1, sum + length, result);
        }
    }
}

bool unique_totals(const std::vector<Path>& paths, const std::vector<int>& lengths) {
    std::vector<int> sums;
    for (const auto& path : paths) {
        totals(path, lengths, 0, 0, sums);
    }
    std::sort(sums.begin(), sums.end());
    return std::adjacent_find(sums.begin(), sums.end()) == sums.end();
}

void trees(const WeightedPair& pair, const std::vector<int>& lengths,
           std::size_t i, int code, std::vector<int>& result) {
    if (i == pair.edges.size()) {
        result.push_back(code);
        return;
    }
    int coefficient = (pair.arm[i] != 2 ? 32 : 0) +
                      (pair.arm[i] != 1 ? 1024 : 0) + (pair.arm[i] == 0 ? 1 : 0);
    for (int length : {1, 2}) {
        if (lengths[pair.edges[i]] & length) {
            trees(pair, lengths, i + 1, code + coefficient * length, result);
        }
    }
}

std::vector<WeightedPair> tree_pairs(const std::vector<Path>& first,
                                     const std::vector<Path>& second,
                                     const std::vector<Edge>& edges) {
    std::vector<WeightedPair> pairs;
    for (const auto& p : first) {
        for (const auto& q : second) {
            std::size_t prefix = 0;
            while (prefix < p.size() && prefix < q.size() && p[prefix] == q[prefix]) {
                ++prefix;
            }
            unsigned visited = 0;
            for (std::size_t i = prefix; i < p.size(); ++i) {
                visited |= 1U << edges[p[i]].second;
            }
            bool disjoint = true;
            for (std::size_t i = prefix; i < q.size(); ++i) {
                if ((visited >> edges[q[i]].second) & 1U) {
                    disjoint = false;
                    break;
                }
            }
            if (disjoint) {
                WeightedPair pair{p, std::vector<int>(p.size(), 0)};
                std::fill(pair.arm.begin() + prefix, pair.arm.end(), 1);
                pair.edges.insert(pair.edges.end(), q.begin() + prefix, q.end());
                pair.arm.resize(pair.edges.size(), 2);
                pairs.push_back(std::move(pair));
            }
        }
    }
    return pairs;
}

std::vector<std::vector<Path>> all_paths(int vertices, const std::vector<Edge>& edges) {
    std::vector<std::vector<Path>> paths(vertices);
    paths[0].push_back({});
    for (std::size_t i = 0; i < edges.size(); ++i) {
        auto [u, v] = edges[i];
        for (auto prefix : paths[u]) {
            prefix.push_back(static_cast<int>(i));
            paths[v].push_back(std::move(prefix));
        }
    }
    return paths;
}

std::vector<Edge> possible_edges(int vertices) {
    std::vector<Edge> edges;
    for (int u = 0; u < vertices - 2; ++u) {
        for (int v = u + 1; v < vertices; ++v) {
            edges.emplace_back(u, v);
        }
    }
    return edges;
}

void print_witness(const Witness& w) {
    std::cout << w.vertices << " vertices, NELP = " << w.nelp << '\n';
    auto possible = possible_edges(w.vertices);
    int digits = w.assignment;
    for (std::size_t i = 0; i < possible.size(); ++i) {
        if ((w.edge_mask >> i) & 1U) {
            auto [u, v] = possible[i];
            std::cout << u << " -> " << v << ", length bits " << digits % 3 + 1 << '\n';
            digits /= 3;
        }
    }
}

int main(int argc, char** argv) {
    int max_vertices = argc > 1 ? std::atoi(argv[1]) : 5;
    int max_edges = argc > 2 ? std::atoi(argv[2]) : 10;
    if (max_vertices < 3 || max_vertices > 6 || max_edges < 2 || max_edges > 10) {
        std::cerr << "Use 3–6 vertices and 2–10 edges.\n";
        return 2;
    }
    std::unordered_map<std::string, Witness> displays;
    std::size_t checked = 0;
    for (int n = 3; n <= max_vertices; ++n) {
        auto possible = possible_edges(n);
        for (std::uint64_t mask = 1; mask < (1ULL << possible.size()); ++mask) {
            std::vector<Edge> edges;
            std::vector<int> indegree(n), outdegree(n);
            for (std::size_t i = 0; i < possible.size(); ++i) {
                if ((mask >> i) & 1U) {
                    auto [u, v] = possible[i];
                    edges.emplace_back(u, v);
                    ++indegree[v];
                    ++outdegree[u];
                }
            }
            bool valid = edges.size() <= static_cast<std::size_t>(max_edges);
            for (int v = 1; v < n; ++v) {
                valid &= indegree[v] > 0 && (v >= n - 2 || outdegree[v] >= 2);
            }
            if (!valid) {
                continue;
            }
            auto paths = all_paths(n, edges);
            const auto& first = paths[n - 2];
            const auto& second = paths[n - 1];
            auto pairs = tree_pairs(first, second, edges);
            int assignments = 1;
            for (std::size_t i = 0; i < edges.size(); ++i) {
                assignments *= 3;
            }
            std::vector<int> lengths(edges.size());
            for (int assignment = 0; assignment < assignments; ++assignment) {
                int digits = assignment;
                for (int& length : lengths) {
                    length = digits % 3 + 1;
                    digits /= 3;
                }
                bool nelp = unique_totals(first, lengths) && unique_totals(second, lengths);
                std::vector<int> support;
                for (const auto& pair : pairs) {
                    trees(pair, lengths, 0, 0, support);
                }
                std::sort(support.begin(), support.end());
                support.erase(std::unique(support.begin(), support.end()), support.end());
                std::string key;
                key.reserve(2 * support.size());
                for (int code : support) {
                    key.push_back(static_cast<char>(code & 255));
                    key.push_back(static_cast<char>(code >> 8));
                }
                auto existing = displays.find(key);
                if (existing == displays.end()) {
                    displays.emplace(std::move(key), Witness{n, mask, assignment, nelp});
                } else if (existing->second.nelp != nelp) {
                    print_witness(existing->second);
                    print_witness(Witness{n, mask, assignment, nelp});
                    return 1;
                }
                ++checked;
            }
        }
        std::cout << "Through " << n << " vertices, checked " << checked
                  << " assignments with " << displays.size() << " display sets.\n" << std::flush;
    }
}
