#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>

int main(int argc, char** argv) {
    constexpr unsigned n = 8192;
    if (argc != 2) return 2;
    std::ifstream input(argv[1], std::ios::binary);
    std::array<unsigned char, n / 8> first{};
    std::array<unsigned char, n / 8> second{};
    std::array<unsigned short, n + 1> row{};
    for (unsigned pair = 0; pair < 256; ++pair) {
        input.read(reinterpret_cast<char*>(first.data()), first.size());
        input.read(reinterpret_cast<char*>(second.data()), second.size());
        if (!input) return 2;
        row.fill(0);
        for (unsigned i = 0; i < n; ++i) {
            unsigned short diagonal = 0;
            const auto bit = (first[i / 8] >> (i % 8)) & 1;
            for (unsigned j = 0; j < n; ++j) {
                const auto above = row[j + 1];
                const auto next = (second[j / 8] >> (j % 8)) & 1;
                row[j + 1] = bit == next ? diagonal + 1 : std::max(above, row[j]);
                diagonal = above;
            }
        }
        std::cout << row[n] << '\n';
    }
}
