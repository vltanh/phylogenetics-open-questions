// Integer sampling and interval-safe classification of NJ/BME agreement.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

class RandomWords {
    std::array<uint64_t, 8192> buffer{};
    size_t index = buffer.size();
    FILE* source;

public:
    explicit RandomWords(const char* path) : source(std::fopen(path, "rb")) {
        if (!source) throw std::runtime_error("cannot open random-word source");
    }
    ~RandomWords() { std::fclose(source); }

    uint64_t next() {
        if (index == buffer.size()) {
            if (std::fread(buffer.data(), sizeof(uint64_t), buffer.size(), source) != buffer.size())
                throw std::runtime_error("random-word source exhausted");
            index = 0;
        }
        return buffer[index++];
    }
};

constexpr int grid_bits = 23;
constexpr int exp_steps = 34;
constexpr uint64_t scale = uint64_t(1) << 63;

uint64_t midpoint_weight(int y) {
    constexpr int shift = 2 * grid_bits + exp_steps - 68;
    const int64_t signed_y = y;
    const uint64_t square = signed_y * signed_y;
    uint64_t value = scale - ((square + (uint64_t(1) << shift) - 1) >> shift);
    for (int i = 0; i < exp_steps; ++i)
        value = (static_cast<__uint128_t>(value) * value) >> 63;
    return value;
}

int sample_coordinate(RandomWords& random) {
    constexpr int cells = 1 << grid_bits;
    while (true) {
        const int center = 2 * int(random.next() & (cells - 1)) + 1 - cells;
        if ((random.next() >> 1) < midpoint_weight(center)) return center;
    }
}

using Edges = std::vector<std::pair<int, int>>;

std::vector<Edges> generate_trees(int n) {
    std::vector<Edges> current{{{0, n}, {1, n}, {2, n}}};
    for (int leaf = 3; leaf < n; ++leaf) {
        std::vector<Edges> next;
        const int middle = n + leaf - 2;
        for (const auto& tree : current) {
            for (size_t e = 0; e < tree.size(); ++e) {
                auto [a, b] = tree[e];
                Edges child = tree;
                child[e] = {a, middle};
                child.emplace_back(b, middle);
                child.emplace_back(leaf, middle);
                next.push_back(std::move(child));
            }
        }
        current = std::move(next);
    }
    return current;
}

uint64_t split_key(std::vector<int> masks) {
    std::sort(masks.begin(), masks.end());
    uint64_t key = 0;
    for (int mask : masks) key = (key << 8) | mask;
    return key;
}

int split_side(const Edges& edges, int n, int root, int parent) {
    if (root < n) return 1 << root;
    int result = 0;
    for (auto [a, b] : edges) {
        if (a == root && b != parent) result |= split_side(edges, n, b, root);
        if (b == root && a != parent) result |= split_side(edges, n, a, root);
    }
    return result;
}

template <int N> struct Tree {
    std::array<int, N * (N - 1) / 2> weights;
    uint64_t splits;
    int shape;
};

template <int N> Tree<N> describe(const Edges& edges) {
    constexpr int vertices = 2 * N - 2;
    std::array<std::array<int, vertices>, vertices> paths{};
    for (int i = 0; i < vertices; ++i) {
        for (int j = 0; j < vertices; ++j) paths[i][j] = i == j ? 0 : vertices;
    }
    std::array<int, vertices> leaves{};
    std::vector<int> splits;
    for (auto [a, b] : edges) {
        paths[a][b] = paths[b][a] = 1;
        if (a < N) ++leaves[b];
        if (b < N) ++leaves[a];
        if (a >= N && b >= N) {
            const int left = split_side(edges, N, a, b);
            splits.push_back(std::min(left, ((1 << N) - 1) ^ left));
        }
    }
    for (int k = 0; k < vertices; ++k)
        for (int i = 0; i < vertices; ++i)
            for (int j = 0; j < vertices; ++j)
                paths[i][j] = std::min(paths[i][j], paths[i][k] + paths[k][j]);
    Tree<N> tree{};
    int pair = 0;
    for (int i = 0; i < N; ++i)
        for (int j = i + 1; j < N; ++j)
            tree.weights[pair++] = 1 << (N - 1 - paths[i][j]);
    tree.splits = split_key(splits);
    const int cherries = std::count(leaves.begin(), leaves.end(), 2);
    int near_pairs = 0;
    for (int i = N; i < vertices; ++i)
        for (int j = i + 1; j < vertices; ++j)
            near_pairs += leaves[i] == 2 && leaves[j] == 2 && paths[i][j] == 2;
    tree.shape = 10 * cherries + near_pairs;
    return tree;
}

template <int N>
std::pair<uint64_t, bool> neighbor_joining(const std::array<int, N * (N - 1) / 2>& data) {
    std::array<std::array<int64_t, N>, N> distance{};
    std::array<int, N> clusters{};
    int pair = 0;
    for (int i = 0; i < N; ++i) {
        clusters[i] = 1 << i;
        for (int j = i + 1; j < N; ++j) distance[i][j] = distance[j][i] = data[pair++];
    }
    std::vector<int> splits;
    int error = 1;
    for (int size = N; size >= 4; --size) {
        int first = -1, second = -1;
        int64_t best = std::numeric_limits<int64_t>::max();
        int64_t runner = best;
        std::array<int64_t, N> totals{};
        for (int i = 0; i < size; ++i)
            for (int j = 0; j < size; ++j) totals[i] += distance[i][j];
        for (int i = 0; i < size; ++i) {
            for (int j = i + 1; j < size; ++j) {
                if (size == 4 && i != 0) continue;
                const int64_t q = size == 4 ? distance[0][j] + distance[j == 1 ? 2 : 1][j == 3 ? 2 : 3]
                    : (size - 2) * distance[i][j] - totals[i] - totals[j];
                if (q < best) {
                    runner = best;
                    best = q;
                    first = i;
                    second = j;
                } else if (q < runner) {
                    runner = q;
                }
            }
        }
        const int uncertainty = size == 4 ? 4 * error : 2 * (3 * size - 4) * error;
        if (int64_t(runner) - best <= uncertainty) return {0, false};
        const int joined = clusters[first] | clusters[second];
        splits.push_back(std::min(joined, joined ^ ((1 << N) - 1)));
        if (size == 4) break;
        std::array<int, N> old{};
        int remaining = 0;
        for (int i = 0; i < size; ++i)
            if (i != first && i != second) old[remaining++] = i;
        auto previous = distance;
        for (int i = 0; i < remaining; ++i) {
            clusters[i] = clusters[old[i]];
            distance[i][i] = 0;
            for (int j = i + 1; j < remaining; ++j)
                distance[i][j] = distance[j][i] = 2 * previous[old[i]][old[j]];
            distance[i][remaining] = distance[remaining][i] =
                previous[first][old[i]] + previous[second][old[i]] - previous[first][second];
        }
        clusters[remaining] = joined;
        distance[remaining][remaining] = 0;
        error *= 3;
    }
    return {split_key(splits), true};
}

template <int N> void experiment(int samples, bool orthant, RandomWords& random) {
    constexpr int width = N * (N - 1) / 2;
    std::vector<Tree<N>> trees;
    std::map<int, std::array<int, 3>> shapes;
    for (const auto& edges : generate_trees(N)) {
        auto tree = describe<N>(edges);
        ++shapes[tree.shape][0];
        trees.push_back(tree);
    }
    int unresolved = 0;
    for (int sample = 0; sample < samples; ++sample) {
        std::array<int, width> data{};
        for (int& value : data) {
            value = sample_coordinate(random);
            if (orthant) value = std::abs(value);
        }
        auto [nj, valid_nj] = neighbor_joining<N>(data);
        if (!valid_nj) {
            ++unresolved;
            continue;
        }
        int best = std::numeric_limits<int>::max(), runner = best;
        const Tree<N>* chosen = nullptr;
        for (const auto& tree : trees) {
            int score = 0;
            for (int j = 0; j < width; ++j) score += tree.weights[j] * data[j];
            if (score < best) {
                runner = best;
                best = score;
                chosen = &tree;
            } else if (score < runner) {
                runner = score;
            }
        }
        if (int64_t(runner) - best <= N * (1 << (N - 2))) {
            ++unresolved;
            continue;
        }
        ++shapes[chosen->shape][1];
        if (nj == chosen->splits) ++shapes[chosen->shape][2];
    }
    std::cout << N << ' ' << samples << ' ' << unresolved << '\n';
    for (const auto& [shape, counts] : shapes)
        std::cout << shape << ' ' << counts[0] << ' ' << counts[1] << ' ' << counts[2] << '\n';
}

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "usage: sample 7|8 SAMPLE_COUNT orthant|quotient RANDOM_WORD_FILE\n";
        return 2;
    }
    const std::string mode = argv[3];
    if (mode != "orthant" && mode != "quotient") throw std::runtime_error("invalid measure mode");
    const bool orthant = mode == "orthant";
    RandomWords random(argv[4]);
    const int n = std::stoi(argv[1]);
    const int samples = std::stoi(argv[2]);
    if (samples <= 0) throw std::runtime_error("positive sample count required");
    if (n == 7) experiment<7>(samples, orthant, random);
    else if (n == 8) experiment<8>(samples, orthant, random);
    else throw std::runtime_error("only n=7 or n=8 supported");
}
