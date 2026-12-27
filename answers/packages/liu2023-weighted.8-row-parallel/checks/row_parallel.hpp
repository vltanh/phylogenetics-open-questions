#pragma once

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <limits>
#include <memory>
#include <stdexcept>
#include <thread>
#include <utility>
#include <vector>

namespace row_parallel {

constexpr auto none = std::numeric_limits<std::size_t>::max();

struct Arc {
    std::size_t vertex;
    double weight;
};

// A locus has one distinct taxon label per leaf.  An unlabeled vertex has
// label 'none'.  Offsets delimit each vertex's arcs in the undirected tree.
struct Tree {
    std::vector<std::size_t> labels;
    std::vector<std::size_t> offsets;
    std::vector<Arc> arcs;
    double scale = 1.0;
    double path_divisor = 1.0;
};

struct Visit {
    std::size_t vertex;
    std::size_t parent;
    double distance;
};

template <class Function>
void walk(const Tree& tree, std::size_t source, std::vector<Visit>& stack, Function f) {
    stack.clear();
    stack.push_back({source, none, 0.0});
    while (!stack.empty()) {
        const Visit visit = stack.back();
        stack.pop_back();
        f(visit);
        for (auto a = tree.offsets[visit.vertex]; a < tree.offsets[visit.vertex + 1]; ++a) {
            const Arc arc = tree.arcs[a];
            if (arc.vertex != visit.parent) {
                stack.push_back({arc.vertex, visit.vertex, visit.distance + arc.weight});
            }
        }
    }
}

inline void normalize_diameter(Tree& tree) {
    std::vector<Visit> stack;
    const auto first = std::find_if(tree.labels.begin(), tree.labels.end(),
                                    [](auto label) { return label != none; });
    if (first == tree.labels.end()) {
        return;
    }
    const auto farthest = [&](std::size_t source) {
        Visit best{source, none, 0.0};
        walk(tree, source, stack, [&](Visit visit) {
            if (tree.labels[visit.vertex] != none && visit.distance > best.distance) {
                best = visit;
            }
        });
        return best;
    };
    const auto endpoint = farthest(static_cast<std::size_t>(first - tree.labels.begin()));
    const auto diameter = farthest(endpoint.vertex).distance;
    tree.path_divisor = diameter > 0.0 ? diameter : 1.0;
    tree.scale = 1.0;
}

struct Matrix {
    std::vector<std::size_t> row;
    // NaN means no locus covers the pair. The diagonal is implicit.
    std::unique_ptr<double[]> values;
};

struct Occurrence {
    std::size_t locus;
    std::size_t vertex;
};

inline std::size_t packed_size(std::size_t taxa) {
    if (taxa < 2) {
        return 0;
    }
    const auto half = taxa / 2;
    const auto other = taxa % 2 == 0 ? taxa - 1 : taxa;
    if (other > (none / sizeof(double)) / half) {
        throw std::length_error("packed matrix is too large");
    }
    return half * other;
}

inline std::size_t add_work(std::size_t a, std::size_t b) {
    if (b > none - a) {
        throw std::length_error("row work exceeds the index type");
    }
    return a + b;
}

inline Matrix average(const std::vector<Tree>& trees, std::size_t taxa, std::size_t workers) {
    if (workers == 0) {
        throw std::invalid_argument("worker count must be positive");
    }
    const auto entries = packed_size(taxa);
    std::vector<std::vector<Occurrence>> occurrences(taxa);
    for (std::size_t locus = 0; locus < trees.size(); ++locus) {
        const Tree& tree = trees[locus];
        for (std::size_t vertex = 0; vertex < tree.labels.size(); ++vertex) {
            const auto taxon = tree.labels[vertex];
            if (taxon != none) {
                occurrences.at(taxon).push_back({locus, vertex});
            }
        }
    }

    Matrix result;
    result.row.resize(taxa + 1);
    std::vector<std::size_t> prefix_cost(taxa + 1);
    for (std::size_t x = 0; x < taxa; ++x) {
        const auto width = taxa - x - 1;
        result.row[x + 1] = result.row[x] + width;
        auto cost = width + 1;
        for (auto hit : occurrences[x]) {
            const Tree& tree = trees[hit.locus];
            cost = add_work(add_work(cost, tree.labels.size()), tree.arcs.size());
        }
        prefix_cost[x + 1] = add_work(prefix_cost[x], cost);
    }
    result.values = std::make_unique_for_overwrite<double[]>(entries);

    auto process_rows = [&](std::size_t begin, std::size_t end) {
        std::vector<Visit> stack;
        std::vector<std::size_t> counts(taxa);
        for (auto x = begin; x < end; ++x) {
            const auto width = taxa - x - 1;
            if (width == 0) {
                continue;
            }
            auto* sums = result.values.get() + result.row[x];
            std::fill_n(sums, width, 0.0);
            std::fill_n(counts.begin(), width, 0);
            for (const auto hit : occurrences[x]) {
                const Tree& tree = trees[hit.locus];
                walk(tree, hit.vertex, stack, [&](Visit visit) {
                    const auto y = tree.labels[visit.vertex];
                    if (y != none && y > x) {
                        const auto column = y - x - 1;
                        const double distance = tree.path_divisor == 1.0
                            ? visit.distance : visit.distance / tree.path_divisor;
                        sums[column] += tree.scale * distance;
                        ++counts[column];
                    }
                });
            }
            for (std::size_t column = 0; column < width; ++column) {
                sums[column] = counts[column] > 0
                    ? sums[column] / static_cast<double>(counts[column])
                    : std::numeric_limits<double>::quiet_NaN();
            }
        }
    };

    workers = std::min(workers, taxa);
    if (workers <= 1) {
        process_rows(0, taxa);
        return result;
    }
    const auto total = prefix_cost.back();
    const auto budget = total / workers + static_cast<std::size_t>(total % workers != 0);
    {
        std::vector<std::jthread> threads;
        std::size_t begin = 0;
        for (std::size_t worker = 0; worker < workers && begin < taxa; ++worker) {
            const auto previous_budget = worker * budget;
            const auto boundary = previous_budget + std::min(budget, total - previous_budget);
            const auto end = static_cast<std::size_t>(std::lower_bound(
                prefix_cost.begin() + static_cast<std::ptrdiff_t>(begin),
                prefix_cost.end(), boundary) - prefix_cost.begin());
            if (begin < end) {
                threads.emplace_back(process_rows, begin, end);
            }
            begin = end;
        }
    }
    return result;
}

}  // namespace row_parallel
