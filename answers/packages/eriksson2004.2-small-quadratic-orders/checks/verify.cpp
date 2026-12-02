#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using Grade = std::array<int, 4>;
using Pair = std::pair<int, int>;

Grade add(Grade x, const Grade& y, int sign = 1) {
    for (int r = 0; r < 4; ++r) x[r] += sign * y[r];
    return x;
}

std::vector<Grade> enumerate_columns(const std::array<int, 6>& parents) {
    std::set<Grade> columns;
    for (int labels = 0; labels < 128; ++labels) {
        Grade counts{};
        for (int child = 1; child < 7; ++child) {
            int parent_state = (labels >> parents[child - 1]) & 1;
            int child_state = (labels >> child) & 1;
            ++counts[2 * parent_state + child_state];
        }
        columns.insert(counts);
    }
    return {columns.begin(), columns.end()};
}

int determinant(const std::vector<Grade>& columns, int rows, int count) {
    if (count == 0) return 1;
    int result = 0;
    int sign = 1;
    for (int row = 0; row < 4; ++row) {
        if (!(rows & (1 << row))) continue;
        result += sign * columns[count - 1][row] *
                  determinant(columns, rows ^ (1 << row), count - 1);
        sign = -sign;
    }
    return count % 2 ? result : -result;
}

bool independent_cone_contains(std::vector<Grade>& selected, const Grade& offset) {
    int count = selected.size();
    for (int rows = 1; rows < 16; ++rows) {
        if (static_cast<int>(std::bitset<4>(rows).count()) != count) continue;
        int denominator = determinant(selected, rows, count);
        if (denominator == 0) continue;

        Grade reconstructed{};
        for (int j = 0; j < count; ++j) {
            Grade column = selected[j];
            selected[j] = offset;
            int numerator = determinant(selected, rows, count);
            selected[j] = column;
            if ((numerator < 0 && denominator > 0) ||
                (numerator > 0 && denominator < 0)) return false;
            reconstructed = add(reconstructed, column, numerator);
        }
        return reconstructed == add(Grade{}, offset, denominator);
    }
    return false;
}

bool cone_contains(const std::vector<Grade>& generators, const Grade& offset,
                   std::vector<Grade>& selected, std::size_t next = 0) {
    if (offset == Grade{}) return true;
    if (!selected.empty() && independent_cone_contains(selected, offset)) return true;
    if (selected.size() == 4) return false;
    for (std::size_t i = next; i < generators.size(); ++i) {
        selected.push_back(generators[i]);
        bool found = cone_contains(generators, offset, selected, i + 1);
        selected.pop_back();
        if (found) return true;
    }
    return false;
}

struct Support {
    std::uint64_t members;
    Grade unit_grade;
    std::vector<int> repeatable;
};

void enumerate_supports(const std::vector<Grade>& columns,
                        const std::vector<std::uint64_t>& compatible,
                        const std::vector<bool>& repeatable,
                        std::vector<Support>& supports, Support current,
                        std::uint64_t remaining) {
    if (current.members) supports.push_back(current);
    while (remaining) {
        int i = 0;
        std::uint64_t bit = 1;
        while (!(remaining & bit)) {
            bit <<= 1;
            ++i;
        }
        remaining ^= bit;
        Support extended{current.members | bit, add(current.unit_grade, columns[i]),
                         current.repeatable};
        if (repeatable[i]) extended.repeatable.push_back(i);
        enumerate_supports(columns, compatible, repeatable, supports, extended,
                           remaining & compatible[i]);
    }
}

bool verify(const std::array<int, 6>& parents, const std::vector<int>& weights) {
    auto columns = enumerate_columns(parents);
    const int n = columns.size();
    if (n != static_cast<int>(weights.size()) || n >= 64) return false;

    std::map<Grade, std::pair<int, Pair>> minima;
    std::set<Grade> ties;
    for (int i = 0; i < n; ++i) {
        for (int j = i; j < n; ++j) {
            Grade grade = add(columns[i], columns[j]);
            int weight = weights[i] + weights[j];
            auto existing = minima.find(grade);
            if (existing == minima.end() || weight < existing->second.first) {
                minima[grade] = {weight, {i, j}};
                ties.erase(grade);
            } else if (weight == existing->second.first) {
                ties.insert(grade);
            }
        }
    }
    if (!ties.empty()) return false;

    std::vector<std::uint64_t> compatible(n);
    std::vector<bool> repeatable(n);
    for (const auto& [grade, weighted_pair] : minima) {
        auto [i, j] = weighted_pair.second;
        if (i == j) repeatable[i] = true;
        else compatible[i] |= std::uint64_t{1} << j;
    }
    std::vector<Support> supports;
    enumerate_supports(columns, compatible, repeatable, supports, Support{},
                       (std::uint64_t{1} << n) - 1);

    std::uint64_t checked = 0;
    std::vector<Grade> signed_columns;
    std::vector<Grade> selected;
    for (auto right = supports.begin(); right != supports.end(); ++right) {
        for (auto left = supports.begin(); left != right; ++left) {
            if (left->members & right->members) continue;
            ++checked;
            signed_columns.clear();
            for (int i : left->repeatable) signed_columns.push_back(columns[i]);
            for (int i : right->repeatable) signed_columns.push_back(add(Grade{}, columns[i], -1));
            Grade offset = add(right->unit_grade, left->unit_grade, -1);
            if (cone_contains(signed_columns, offset, selected)) {
                std::cerr << "Standard-support collision: masks " << left->members
                          << " and " << right->members << '\n';
                return false;
            }
        }
    }
    std::cout << n << " columns, " << minima.size() << " quadratic grades, "
              << supports.size() << " supports, " << checked << " disjoint pairs: passed\n";
    return true;
}

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Usage: verify checks/certificates.txt\n";
        return 1;
    }
    std::ifstream input(argv[1]);
    for (const std::array<int, 6>& expected : {std::array{0, 0, 1, 1, 2, 2},
                                                std::array{0, 0, 1, 1, 3, 3}}) {
        std::array<int, 6> parents{};
        int count = 0;
        for (int& parent : parents) input >> parent;
        input >> count;
        if (!input || parents != expected || count < 1 || count >= 64) return 1;
        std::vector<int> weights(count);
        for (int& weight : weights) {
            input >> weight;
            if (weight < 1 || weight > 1000000) return 1;
        }
        if (!input || !verify(parents, weights)) return 1;
    }
    return (input >> std::ws).eof() ? 0 : 1;
}
