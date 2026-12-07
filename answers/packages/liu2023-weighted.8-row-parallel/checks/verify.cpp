#include "row_parallel.hpp"

#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <string_view>
#include <tuple>

using row_parallel::Tree;
using row_parallel::none;
using Edge = std::tuple<std::size_t, std::size_t, double>;

Tree tree_from_edges(std::vector<std::size_t> labels, const std::vector<Edge>& edges) {
    Tree t;
    t.labels = std::move(labels);
    t.offsets.resize(t.labels.size() + 1);
    for (const auto& [i, j, weight] : edges) {
        ++t.offsets[i + 1];
        ++t.offsets[j + 1];
    }
    std::partial_sum(t.offsets.begin(), t.offsets.end(), t.offsets.begin());
    t.arcs.resize(t.offsets.back());
    auto next = t.offsets;
    for (const auto& [i, j, weight] : edges) {
        t.arcs[next[i]++] = {j, weight};
        t.arcs[next[j]++] = {i, weight};
    }
    return t;
}

Tree fixture(std::vector<std::size_t> labels, std::mt19937_64& random, bool comb,
             std::ostream* newick = nullptr) {
    const auto leaves = labels.size();
    std::vector<Edge> edges;
    const auto build = [&](auto recur, std::size_t left, std::size_t right,
                           std::size_t parent) -> void {
        std::size_t child;
        double weight;
        if (right - left == 1) {
            child = left;
            weight = 1.0;
            if (newick) {
                *newick << 't' << labels[left];
            }
        } else {
            child = labels.size();
            labels.push_back(none);
            weight = static_cast<double>(1 + (random() % 16)) / 16.0;
            const auto middle = comb ? left + 1 : left + (right - left) / 2;
            if (newick) {
                *newick << '(';
            }
            recur(recur, left, middle, child);
            if (newick) {
                *newick << ',';
            }
            recur(recur, middle, right, child);
            if (newick) {
                *newick << ')' << weight;
            }
        }
        edges.emplace_back(child, parent, weight);
    };

    labels.push_back(none);
    if (newick) {
        *newick << '(';
    }
    build(build, 0, leaves / 3, leaves);
    if (newick) {
        *newick << ',';
    }
    build(build, leaves / 3, 2 * leaves / 3, leaves);
    if (newick) {
        *newick << ',';
    }
    build(build, 2 * leaves / 3, leaves, leaves);
    if (newick) {
        *newick << ");\n";
    }
    return tree_from_edges(std::move(labels), edges);
}

// Independent distance oracle for small cases. It uses the edge weights
// and Floyd--Warshall on the full vertex set.
std::vector<double> reference(const std::vector<Tree>& trees, std::size_t taxa,
                              bool normalize) {
    const double inf = std::numeric_limits<double>::infinity();
    std::vector<double> sum(taxa * taxa);
    std::vector<std::size_t> count(taxa * taxa);
    for (const auto& t : trees) {
        const auto n = t.labels.size();
        std::vector<double> path(n * n, inf);
        for (std::size_t i = 0; i < n; ++i) {
            path[i * n + i] = 0.0;
            for (auto a = t.offsets[i]; a < t.offsets[i + 1]; ++a) {
                path[i * n + t.arcs[a].vertex] = t.arcs[a].weight;
            }
        }
        for (std::size_t k = 0; k < n; ++k) {
            for (std::size_t i = 0; i < n; ++i) {
                for (std::size_t j = 0; j < n; ++j) {
                    auto& cell = path[i * n + j];
                    cell = std::min(cell, path[i * n + k] + path[k * n + j]);
                }
            }
        }
        double diameter = 0.0;
        for (std::size_t i = 0; i < n; ++i) {
            for (std::size_t j = 0; j < n; ++j) {
                if (t.labels[i] != none && t.labels[j] != none) {
                    diameter = std::max(diameter, path[i * n + j]);
                }
            }
        }
        for (std::size_t i = 0; i < n; ++i) {
            for (std::size_t j = 0; j < n; ++j) {
                if (t.labels[i] != none && t.labels[j] != none) {
                    const auto pair = t.labels[i] * taxa + t.labels[j];
                    const auto divisor = normalize && diameter > 0.0 ? diameter : 1.0;
                    sum[pair] += t.scale * (path[i * n + j] / divisor);
                    ++count[pair];
                }
            }
        }
    }
    for (std::size_t i = 0; i < sum.size(); ++i) {
        sum[i] = count[i] == 0 ? std::numeric_limits<double>::quiet_NaN()
                              : sum[i] / static_cast<double>(count[i]);
    }
    return sum;
}

void check_weight_boundaries() {
    const auto tiny = std::ldexp(1.0, -1070);
    auto short_tree = tree_from_edges({0, 1, 2, none},
        {{0, 3, tiny}, {1, 3, tiny}, {2, 3, tiny}});
    row_parallel::normalize_diameter(short_tree);
    assert(short_tree.path_divisor == 2 * tiny);
    const auto normalized = row_parallel::average({short_tree}, 4, 3);
    assert(normalized.values[normalized.row[0]] == 1.0);
    assert(normalized.values[normalized.row[0] + 1] == 1.0);
    assert(std::isnan(normalized.values[normalized.row[0] + 2]));

    auto first = tree_from_edges({0, 1, 2, none},
        {{0, 3, 1}, {1, 3, 1}, {2, 3, 1}});
    auto second = tree_from_edges({0, 1, 3, none},
        {{0, 3, 2}, {1, 3, 2}, {2, 3, 2}});
    first.scale = 2.0;
    second.scale = 0.0;
    const auto mixed = row_parallel::average({first, second}, 4, 4);
    assert(mixed.values[mixed.row[0]] == 2.0);
    assert(mixed.values[mixed.row[0] + 2] == 0.0);
    assert(std::isnan(mixed.values[mixed.row[2]]));

    const auto empty = row_parallel::average({}, 0, 1);
    assert(empty.row == std::vector<std::size_t>{0});
    assert(row_parallel::packed_size(6) == 15);
    assert(row_parallel::packed_size(7) == 21);
    try {
        (void)row_parallel::average({}, none, 1);
        assert(false && "oversized packed storage must be rejected");
    } catch (const std::length_error&) {
    }
    try {
        (void)row_parallel::add_work(none, 1);
        assert(false && "oversized row work must be rejected");
    } catch (const std::length_error&) {
    }
}

void check() {
    std::mt19937_64 random(7131997);
    std::size_t compared = 0;
    for (std::size_t trial = 0; trial < 150; ++trial) {
        const std::size_t taxa = 4 + random() % 32;
        std::vector<Tree> trees;
        for (std::size_t g = 0, loci = random() % 12; g < loci; ++g) {
            std::vector<std::size_t> leaves(taxa);
            std::iota(leaves.begin(), leaves.end(), 0);
            std::shuffle(leaves.begin(), leaves.end(), random);
            leaves.resize(3 + random() % (taxa - 2));
            trees.push_back(fixture(std::move(leaves), random, g % 2 == 0));
        }
        if (trial % 3 == 0) {
            auto zero = tree_from_edges({0, 1, 2, none}, {{0, 3, 0}, {1, 3, 0}, {2, 3, 0}});
            trees.push_back(std::move(zero));
        }
        for (const bool normalize : {false, true}) {
            if (normalize) {
                for (auto& t : trees) {
                    row_parallel::normalize_diameter(t);
                }
            }
            const auto oracle = reference(trees, taxa, normalize);
            const auto serial = row_parallel::average(trees, taxa, 1);
            for (const std::size_t threads : {2, 3, 8}) {
                const auto parallel = row_parallel::average(trees, taxa, threads);
                for (std::size_t x = 0; x < taxa; ++x) {
                    for (std::size_t y = x + 1; y < taxa; ++y) {
                        const auto idx = serial.row[x] + y - x - 1;
                        const auto expected = oracle[x * taxa + y];
                        if (std::isnan(expected)) {
                            assert(std::isnan(parallel.values[idx]));
                            assert(std::isnan(serial.values[idx]));
                        } else {
                            assert(std::abs(parallel.values[idx] - expected) < 1e-12);
                            assert(parallel.values[idx] == serial.values[idx]);
                        }
                        ++compared;
                    }
                }
            }
        }
    }
    check_weight_boundaries();
    std::cout << compared << " pair checks and weighted boundary checks passed\n";
}

int main(int argc, char** argv) {
    if (argc == 1) {
        check();
        return 0;
    }
    if (argc < 4 || argc > 6) {
        std::cerr << "usage: verify [taxa loci threads [balanced|comb [newick-file]]]\n";
        return 2;
    }
    const auto taxa = std::stoull(argv[1]);
    const auto loci = std::stoull(argv[2]);
    const auto threads = std::stoull(argv[3]);
    if (taxa < 3 || loci < 1 || threads < 1) {
        return 2;
    }
    const bool comb = argc >= 5 && std::string_view(argv[4]) == "comb";
    std::ofstream newick;
    if (argc == 6) {
        newick.open(argv[5]);
        newick << std::setprecision(16);
        if (!newick) {
            return 2;
        }
    }
    std::mt19937_64 random(338889);
    std::vector<Tree> trees;
    std::vector<std::size_t> labels(taxa);
    std::iota(labels.begin(), labels.end(), 0);
    for (std::size_t g = 0; g < loci; ++g) {
        std::shuffle(labels.begin(), labels.end(), random);
        trees.push_back(fixture(labels, random, comb, newick.is_open() ? &newick : nullptr));
    }
    const auto start = std::chrono::steady_clock::now();
    const auto matrix = row_parallel::average(trees, taxa, threads);
    const auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start);
    const auto checksum = std::accumulate(matrix.values.get(),
                                          matrix.values.get() + matrix.row.back(), 0.0);
    std::cout << taxa << ' ' << loci << ' ' << threads << ' ' << elapsed.count()
              << ' ' << std::setprecision(17) << checksum << '\n';
}
