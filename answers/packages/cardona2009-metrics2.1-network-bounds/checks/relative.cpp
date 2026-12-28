#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

// Input rows omit the diagonal and use one byte per entry.
template<int N>
int solve() {
    constexpr int length = N * (N - 1);
    using Matrix = std::array<unsigned char, length>;
    using Order = std::array<int, N>;
    std::vector<Matrix> profiles;
    std::vector<int> score;
    std::vector<std::array<int, 2*N>> costs;
    Matrix entry{};
    while (std::cin.read(reinterpret_cast<char*>(entry.data()), length)) {
        if (*std::min_element(entry.begin(), entry.end()) == 0 ||
            *std::max_element(entry.begin(), entry.end()) > 2*N) return 1;
        std::array<int, 2*N> cost{};
        for (int c = 1; c < 2*N; ++c) {
            for (int v : entry) cost[c] += std::abs(v - c);
        }
        costs.push_back(cost);
        int total = cost[2];
        if (!score.empty() && score.back() < total) return 1;
        profiles.push_back(entry);
        score.push_back(total);
    }
    if (!std::cin.eof() || std::cin.gcount() || profiles.empty()) return 1;

    // At each threshold, absolute distance counts differing indicator bits.
    // Pairing opposite ranks maximizes the row or column disagreement bound.
    using Counts = std::array<unsigned char, N>;
    struct Cut {
        Counts out{};
        Counts in{};
    };
    using Piece = std::array<Cut, 2*N>;
    std::vector<Piece> bounds(profiles.size());
    for (std::size_t i = 0; i < profiles.size(); ++i) {
        for (int c = 1; c < 2*N; ++c) {
            auto& b = bounds[i][c];
            int k = 0;
            for (int x = 0; x < N; ++x) {
                for (int y = 0; y < N; ++y) {
                    if (x != y && profiles[i][k++] > c) {
                        ++b.out[x];
                        ++b.in[y];
                    }
                }
            }
            std::sort(b.out.begin(), b.out.end());
            std::sort(b.in.begin(), b.in.end());
        }
    }
    auto relaxed = [&](std::size_t i, std::size_t j) {
        int value = 0;
        for (int c = 1; c < 2*N; ++c) {
            const auto& a = bounds[i][c];
            const auto& b = bounds[j][c];
            int row = length, col = length;
            for (int x = 0; x < N; ++x) {
                row -= std::abs(a.out[x] + b.out[N-x-1] - (N-1));
                col -= std::abs(a.in[x] + b.in[N-x-1] - (N-1));
            }
            value += std::min(row, col);
        }
        return value;
    };
    int best = -1;
    std::uint64_t tested = 0;
    std::size_t left = 0, right = 0;
    Order best_order{};
    // Larger indices can only decrease the sum of distances to the constant matrix 2.
    for (std::size_t i = 0; i < profiles.size() && 2 * score[i] > best; ++i) {
        std::vector<Matrix> transforms;
        std::vector<Order> orders;

        for (std::size_t j = i; j < profiles.size() && score[i] + score[j] > best; ++j) {
            bool skip = false;
            for (int c = 1; c < 2*N; ++c) {
                if (costs[i][c] + costs[j][c] <= best) {
                    skip = true;
                    break;
                }
            }
            if (skip || relaxed(i, j) <= best) continue;
            if (transforms.empty()) {
                Order order{};
                std::iota(order.begin(), order.end(), 0);
                do {
                    Matrix permuted{};
                    int k = 0;
                    for (int x : order) {
                        for (int y : order) {
                            if (x != y) permuted[k++] = profiles[i][x * (N - 1) + y - (x < y)];
                        }
                    }
                    transforms.push_back(permuted);
                    orders.push_back(order);
                } while (std::next_permutation(order.begin(), order.end()));
            }
            for (std::size_t p = 0; p < transforms.size(); ++p) {
                int distance = 0;
                for (int k = 0; k < length; ++k) {
                    distance += std::abs(int(transforms[p][k]) - int(profiles[j][k]));
                }
                if (distance > best) {
                    best = distance;
                    best_order = orders[p];
                    left = i;
                    right = j;
                }
            }
            tested += orders.size();
        }
    }
    std::cout << best << ' ' << tested << ' ' << left << ' ' << right;
    for (int x : best_order) std::cout << ' ' << x;
    std::cout << '\n';
    return 0;
}

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    std::string n = argv[1];
    if (n == "2") return solve<2>();
    if (n == "3") return solve<3>();
    if (n == "4") return solve<4>();
    if (n == "5") return solve<5>();
    if (n == "6") return solve<6>();
    if (n == "7") return solve<7>();
    if (n == "8") return solve<8>();
    return 1;
}
