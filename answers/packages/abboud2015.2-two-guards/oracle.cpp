// Exact LCS of three words. The two planes retain adjacent prefixes of x.
#include <algorithm>
#include <iostream>
#include <string>
#include <vector>

int main() {
    std::string x, y, z;
    while (std::cin >> x >> y >> z) {
        const auto stride = z.size() + 1;
        std::vector<std::size_t> prev((y.size() + 1) * stride), curr(prev);
        for (char c : x) {
            for (std::size_t i = 1; i <= y.size(); ++i) {
                std::size_t left = 0;
                const auto base = i * stride;
                for (std::size_t j = 1; j <= z.size(); ++j) {
                    const auto pos = base + j;
                    left = std::max({left, prev[pos], curr[pos - stride]});
                    if (c == y[i - 1] && c == z[j - 1]) {
                        left = std::max(left, 1 + prev[pos - stride - 1]);
                    }
                    curr[pos] = left;
                }
            }
            prev.swap(curr);
        }
        std::cout << prev.back() << '\n';
    }
}
