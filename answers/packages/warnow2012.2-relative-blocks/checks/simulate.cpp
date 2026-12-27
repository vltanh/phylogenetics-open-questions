// Simulated binary words on a balanced tree. The two flags for each letter
// select a transmission and a possible independent inserted state.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

struct Simulation {
    std::mt19937_64 rng;
    unsigned deletion, insertion, flip;
    std::vector<unsigned> labels;
    std::uint64_t losses = 0, gains = 0, changes = 0;
    unsigned tip = 0;

    std::string branch(const std::string& parent) {
        std::string out;
        out.reserve(parent.size() + parent.size() / 16);
        for (char a : parent) {
            auto u = rng();
            auto event = u & 65535;
            if (event < deletion) {
                ++losses;
                continue;
            }
            bool change = ((u >> 16) & 65535) < flip;
            changes += change;
            out.push_back(change ? (a == '0' ? '1' : '0') : a);
            if (event < deletion + insertion) {
                ++gains;
                out.push_back(char('0' + (u >> 32 & 1)));
            }
        }
        return out;
    }

    void visit(unsigned height, const std::string& word) {
        if (height == 0) {
            std::cout << ">t" << labels.at(tip++) << '\n' << word << '\n';
            return;
        }
        visit(height - 1, branch(word));
        visit(height - 1, branch(word));
    }
};

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    if (argc != 7) {
        std::cerr << "usage: simulate height length seed deletion insertion flip\n";
        return 1;
    }
    unsigned height = std::stoul(argv[1]);
    auto length = std::stoull(argv[2]);
    auto seed = std::stoull(argv[3]);
    auto d = std::stoull(argv[4]), i = std::stoull(argv[5]), f = std::stoull(argv[6]);
    if (height < 2 || height > 20 || !length || d >= 65536 || i > 65536 ||
        d+i > 65536 || f >= 32768) throw std::invalid_argument("invalid simulation parameters");
    Simulation sim{std::mt19937_64(seed), unsigned(d), unsigned(i), unsigned(f),
                   std::vector<unsigned>(1u << height)};
    std::iota(sim.labels.begin(), sim.labels.end(), 0);
    for (auto k = sim.labels.size(); k > 1; --k)
        std::swap(sim.labels[k-1], sim.labels[sim.rng() % k]);
    std::cerr << "tips";
    for (auto label : sim.labels) std::cerr << ' ' << label;
    std::cerr << '\n';
    std::string root(length, '0');
    for (auto& a : root) a = char('0' + (sim.rng() & 1));
    sim.visit(height, root);
    std::cerr << "losses " << sim.losses << " gains " << sim.gains
              << " changes " << sim.changes << '\n';
    return !std::cout;
}
