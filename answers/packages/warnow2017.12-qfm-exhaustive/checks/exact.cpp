// Exact enumeration for the weighted QFM pass lemma. See docs/paper.tex.
// Build with: c++ -O3 -std=c++17 checks/exact.cpp -o /path/to/qfm-check
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <utility>
#include <vector>

using Mask = std::uint32_t;
using Count = std::int64_t;
// Lexicographic comparison uses score first and satisfied multiplicity second.
using Rank = std::pair<Count, Count>;

struct Quartet {
    std::array<int, 4> taxa;
    std::array<Mask, 8> fourierIndices;
};

int leafCount;
Mask allLeaves;
std::vector<int> mass;
std::vector<bool> treeCut;
std::vector<Mask> clades;
std::vector<Quartet> quartets;
std::vector<Rank> ranks;
std::vector<Count> seenLocks;
Count passNumber;
bool unitRoot;
bool allAnchors;
std::vector<Mask> witness;
Count assignments;
Count localMaxima;

int population(Mask side) {
    return __builtin_popcount(side);
}

bool feasible(Mask side) {
    const int left = population(side);
    return left >= 2 && leafCount - left >= 2;
}

// A shape serializes a rooted unordered full binary tree as x or (left right).
std::vector<std::vector<std::string>> rootedShapes(int limit) {
    std::vector<std::vector<std::string>> shapes(limit + 1);
    shapes[1].push_back("x");
    for (int size = 2; size <= limit; ++size) {
        for (int left = 1; left <= size / 2; ++left) {
            const int right = size - left;
            for (std::size_t i = 0; i < shapes[left].size(); ++i) {
                for (std::size_t j = 0; j < shapes[right].size(); ++j) {
                    if (left != right || i <= j) {
                        shapes[size].push_back("(" + shapes[left][i] + shapes[right][j] + ")");
                    }
                }
            }
        }
    }
    return shapes;
}

Mask readClades(const std::string& shape, std::size_t& position, int& nextLeaf) {
    Mask side;
    if (shape[position++] == 'x') {
        side = Mask{1} << nextLeaf++;
    } else {
        const Mask left = readClades(shape, position, nextLeaf);
        const Mask right = readClades(shape, position, nextLeaf);
        assert(shape[position] == ')');
        ++position;
        side = left | right;
    }
    clades.push_back(side);
    treeCut[side] = true;
    treeCut[allLeaves ^ side] = true;
    return side;
}

void listQuartets() {
    quartets.clear();
    for (int a = 0; a < leafCount; ++a) {
        for (int b = a + 1; b < leafCount; ++b) {
            for (int c = b + 1; c < leafCount; ++c) {
                for (int d = c + 1; d < leafCount; ++d) {
                    std::array<Mask, 4> bits = {
                        Mask{1} << a, Mask{1} << b, Mask{1} << c, Mask{1} << d,
                    };
                    const Mask support = bits[0] | bits[1] | bits[2] | bits[3];
                    Mask firstPair = 0;
                    for (Mask clade : clades) {
                        Mask restriction = clade & support;
                        if (population(restriction) == 2) {
                            if (!(restriction & bits[0])) {
                                restriction ^= support;
                            }
                            assert(firstPair == 0 || firstPair == restriction);
                            firstPair = restriction;
                        }
                    }
                    assert(firstPair != 0);
                    // Put the displayed pairs in positions 0,1 and 2,3.
                    for (int i = 1; i < 4; ++i) {
                        if (firstPair & bits[i]) {
                            std::swap(bits[1], bits[i]);
                            break;
                        }
                    }
                    quartets.push_back({{a, b, c, d}, {
                        0, support, bits[0] | bits[1], bits[2] | bits[3],
                        bits[0] | bits[2], bits[0] | bits[3],
                        bits[1] | bits[2], bits[1] | bits[3],
                    }});
                }
            }
        }
    }
}

struct PairTerm {
    int y, z;
    Count sign;
};

std::vector<PairTerm> terms[19][19];

void preparePairScores() {
    for (auto& row : terms)
        for (auto& entries : row)
            entries.clear();
    for (const auto& q : quartets) {
        for (int d : q.taxa) {
            for (int x : q.taxa) {
                if (x == d) continue;
                const Mask pair = (Mask{1} << d) | (Mask{1} << x);
                Mask rest = q.fourierIndices[1] ^ pair;
                int y = __builtin_ctz(rest);
                int z = __builtin_ctz(rest & (rest - 1));
                const bool displayed = q.fourierIndices[2] == pair || q.fourierIndices[3] == pair;
                terms[d][x].push_back({y, z, displayed ? 1 : -1});
            }
        }
    }
}

// Every nonunit descendant has a last dummy satisfying every inequality.
bool passesLastCutTest() {
    const Count total = std::accumulate(mass.begin(), mass.end(), Count{0});
    if (total == leafCount) return true;
    for (int d = 0; d < leafCount; ++d) {
        if (mass[d] < 2) continue;
        bool possible = true;
        for (int x = 0; x < leafCount; ++x) {
            if (x == d) continue;
            Count signedPairs = 0;
            for (const auto& term : terms[d][x])
                signedPairs += term.sign * mass[term.y] * mass[term.z];
            // Cancel m_d m_x and multiply both sides by two.
            if (2 * signedPairs > (mass[d] - 1) * (total - mass[d] - mass[x])) {
                possible = false;
                break;
            }
        }
        if (possible) return true;
    }
    return false;
}

// Each quartet contributes the Fourier coefficients in the paper.
// Accumulate coefficients and evaluate the two Fourier polynomials together.
void calculateRanks() {
    std::fill(ranks.begin(), ranks.end(), Rank{});
    constexpr std::array<int, 8> scoreCoefficient = {-1, -1, 3, 3, -1, -1, -1, -1};
    constexpr std::array<int, 8> satisfiedCoefficient = {1, 1, 1, 1, -1, -1, -1, -1};
    for (const auto& quartet : quartets) {
        const auto [a, b, c, d] = quartet.taxa;
        const Count weight = Count{mass[a]} * mass[b] * mass[c] * mass[d];
        for (int term = 0; term < 8; ++term) {
            auto& [score, satisfied] = ranks[quartet.fourierIndices[term]];
            score += scoreCoefficient[term] * weight;
            satisfied += satisfiedCoefficient[term] * weight;
        }
    }
    for (Mask width = 1; width <= allLeaves; width *= 2) {
        for (Mask block = 0; block <= allLeaves; block += 2 * width) {
            for (Mask offset = block; offset < block + width; ++offset) {
                const auto [leftScore, leftSatisfied] = ranks[offset];
                const auto [rightScore, rightSatisfied] = ranks[offset + width];
                ranks[offset] = {leftScore + rightScore, leftSatisfied + rightSatisfied};
                ranks[offset + width] = {leftScore - rightScore, leftSatisfied - rightSatisfied};
            }
        }
    }
    for (auto& [score, satisfied] : ranks) {
        assert(score % 8 == 0 && satisfied % 8 == 0);
        score /= 8;
        satisfied /= 8;
    }
}

// Search precisely the complete passes that never exceed the starting score.
// Only the locked set is needed since it determines the current side.
bool hasStalledPass(Mask start, Mask locked) {
    if (seenLocks[locked] == passNumber) {
        return false;
    }
    seenLocks[locked] = passNumber;
    const Mask side = start ^ locked;
    Rank best = {};
    Mask choices = 0;
    for (Mask free = allLeaves ^ locked; free != 0; free &= free - 1) {
        const Mask flip = free & (Mask{0} - free);
        const Mask after = side ^ flip;
        if (!feasible(after)) {
            continue;
        }
        if (choices == 0 || ranks[after] > best) {
            best = ranks[after];
            choices = flip;
        } else if (ranks[after] == best) {
            choices |= flip;
        }
    }
    if (choices == 0) {
        return true;
    }
    if (best.first > ranks[start].first) {
        return false;
    }
    for (; choices != 0; choices &= choices - 1) {
        const Mask flip = choices & (Mask{0} - choices);
        witness.push_back(flip);
        if (hasStalledPass(start, locked | flip)) {
            return true;
        }
        witness.pop_back();
    }
    return false;
}

bool improvesImmediately(Mask side) {
    for (int taxon = 0; taxon < leafCount; ++taxon) {
        const Mask after = side ^ (Mask{1} << taxon);
        if (feasible(after) && ranks[after].first > ranks[side].first) {
            return true;
        }
    }
    return false;
}

void checkAssignment(const std::string& shape) {
    ++assignments;
    calculateRanks();
    // Keep the orientation that puts leaf zero on the named side.
    for (Mask start = 1; start <= allLeaves; start += 2) {
        if (!feasible(start) || treeCut[start] || improvesImmediately(start)) {
            continue;
        }
        ++localMaxima;
        ++passNumber;
        witness.clear();
        if (hasStalledPass(start, 0)) {
            std::cerr << "Stalled nonedge cut " << start << " in shape " << shape << " with masses";
            for (int weight : mass) {
                std::cerr << ' ' << weight;
            }
            std::cerr << " and move masks";
            for (Mask bit : witness) {
                std::cerr << ' ' << bit;
            }
            std::cerr << '\n';
            std::exit(1);
        }
    }
}

void enumerateMasses(const std::string& shape, int at, int surplus) {
    if (at == leafCount - 1) {
        if (!allAnchors && surplus >= mass[0]) return;
        mass[at] = 1 + surplus;
        if (!unitRoot || passesLastCutTest()) checkAssignment(shape);
        return;
    }
    // Designate a maximum-mass leaf as the anchor.
    const int cap = (at == 0 || allAnchors) ? surplus : std::min(surplus, mass[0]-1);
    for (int add = 0; add <= cap; ++add) {
        mass[at] = 1 + add;
        enumerateMasses(shape, at + 1, surplus - add);
    }
}

int main(int argc, char** argv) {
    unitRoot = argc == 4 && std::string(argv[3]) == "--unit-root";
    allAnchors = argc == 4 && std::string(argv[3]) == "--all-anchors";
    if (argc != 3 && !unitRoot && !allAnchors) {
        std::cerr << "Usage: qfm-check CURRENT_MIN TOTAL_MAX [--unit-root|--all-anchors]\n";
        return 2;
    }
    const int minSize = std::atoi(argv[1]);
    const int maxTotal = std::atoi(argv[2]);
    if (minSize < 5 || minSize > maxTotal || maxTotal > 19) {
        std::cerr << "Expected 5 <= CURRENT_MIN <= TOTAL_MAX <= 19.\n";
        return 2;
    }
    const auto shapes = rootedShapes(maxTotal - 1);
    for (leafCount = minSize; leafCount <= maxTotal; ++leafCount) {
        allLeaves = (Mask{1} << leafCount) - 1;
        mass.resize(leafCount);
        treeCut.resize(allLeaves + 1);
        ranks.resize(allLeaves + 1);
        seenLocks.assign(allLeaves + 1, 0);
        passNumber = 0;
        assignments = 0;
        localMaxima = 0;
        for (const auto& shape : shapes[leafCount - 1]) {
            std::fill(treeCut.begin(), treeCut.end(), false);
            clades.clear();
            std::size_t position = 0;
            int nextLeaf = 1;
            const Mask root = readClades(shape, position, nextLeaf);
            assert(root == allLeaves - 1 && position == shape.size() && nextLeaf == leafCount);
            listQuartets();
            if (unitRoot) preparePairScores();
            const int first = unitRoot ? maxTotal - leafCount : 0;
            for (int surplus = first; surplus <= maxTotal - leafCount; ++surplus) {
                // A unit-mass tree can always be anchored at a cherry.
                if (!allAnchors && surplus == 0 && shape[1] != 'x') continue;
                enumerateMasses(shape, 0, surplus);
            }
        }
        const Count cutsPerAssignment = (Count{1} << (leafCount - 1)) - 2 * leafCount + 2;
        std::cout << leafCount << ' ' << shapes[leafCount - 1].size() << ' '
                  << assignments << ' ' << assignments * cutsPerAssignment << ' '
                  << localMaxima << std::endl;
    }
}
