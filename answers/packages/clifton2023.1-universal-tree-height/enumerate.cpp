// Independent complete search by root sizes. Build with a C++17 compiler.
// lower: unrestricted 27-leaf hosts; height: 28-leaf hosts of height <= 11.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>

using Bits = std::array<std::uint64_t, 14>;  // 850 shape codes through order 12.

struct Host {
    int left = -1, right = -1, height = 0;
    Bits deck{}, first{}, second{};
};

class Enumeration {
    bool height_limit;
    int raw_limit;
    std::vector<std::pair<int, int>> patterns{{-1, -1}};
    std::array<Bits, 13> required{};
    std::vector<std::pair<int,int>> interior13;
    std::vector<std::vector<int>> raw;
    std::deque<Host> hosts;
    std::map<std::pair<int, int>, std::vector<int>> memo;

    static bool has(const Bits& bits, int i) {
        return ((bits[i / 64] >> (i % 64)) & 1) != 0;
    }

    static void set(Bits& bits, int i) {
        bits[i / 64] |= std::uint64_t(1) << (i % 64);
    }

    static Bits combine(const Host& x, const Host& y) {
        Bits result;
        for (unsigned w = 0; w < result.size(); ++w)
            result[w] = x.deck[w] | y.deck[w] |
                        (x.first[w] & y.second[w]) | (x.second[w] & y.first[w]);
        return result;
    }

    bool complete(const Bits& deck, int order) const {
        for (unsigned w = 0; w < deck.size(); ++w)
            if (required[order][w] & ~deck[w]) return false;
        return true;
    }

    int save(int left, int right, const Bits& deck) {
        Host host;
        host.left = left;
        host.right = right;
        host.deck = deck;
        if (left >= 0) host.height = 1 + std::max(hosts[left].height, hosts[right].height);
        for (int i = 1; i < static_cast<int>(patterns.size()); ++i) {
            if (has(deck, patterns[i].first)) set(host.first, i);
            if (has(deck, patterns[i].second)) set(host.second, i);
        }
        hosts.push_back(host);
        return static_cast<int>(hosts.size()) - 1;
    }

    bool displays_join(int host, int a, int b) const {
        const Host& h = hosts[host];
        if (h.left < 0) return false;
        const Bits& x = hosts[h.left].deck;
        const Bits& y = hosts[h.right].deck;
        return (has(x, a) && has(y, b)) || (has(x, b) && has(y, a)) ||
               displays_join(h.left, a, b) || displays_join(h.right, a, b);
    }

    void list_patterns() {
        std::vector<std::vector<int>> layer(13);
        layer[1] = {0};
        set(required[1], 0);
        for (int n = 2; n <= 12; ++n) {
            for (int i = 1; i <= n / 2; ++i) {
                for (int a : layer[i]) for (int b : layer[n - i]) {
                    if (2 * i == n && a > b) continue;
                    int id = static_cast<int>(patterns.size());
                    patterns.emplace_back(a, b);
                    layer[n].push_back(id);
                    set(required[n], id);
                }
            }
        }
        assert(patterns.size() == 850 && layer[12].size() == 451);
        for (int i = 2; i <= 6; ++i)
            for (int a : layer[i]) for (int b : layer[13 - i]) interior13.emplace_back(a, b);
        assert(interior13.size() == 983 - 451);
    }

public:
    explicit Enumeration(bool bounded) : height_limit(bounded),
        raw_limit(bounded ? 17 : 16), raw(raw_limit + 1) {
        list_patterns();
        Bits tip{};
        set(tip, 0);
        raw[1].push_back(save(-1, -1, tip));
        for (int n = 2; n <= raw_limit; ++n) {
            for (int i = 1; i <= n / 2; ++i) {
                for (int a : raw[i]) for (int b : raw[n - i]) {
                    if (2 * i == n && a > b) continue;
                    raw[n].push_back(save(a, b, combine(hosts[a], hosts[b])));
                }
            }
        }
    }

    const std::vector<int>& search(int q, int n) {
        const auto key = std::make_pair(q, n);
        auto [it, inserted] = memo.try_emplace(key);
        auto& found = it->second;
        if (!inserted) return found;
        if (n <= raw_limit) {
            for (int t : raw[n])
                if ((!height_limit || hosts[t].height < q) && complete(hosts[t].deck, q))
                    found.push_back(t);
            return found;
        }
        for (int small = 1; small <= n / 2; ++small) {
            // The pendant extension of each (q-1)-target must occur. If the
            // smaller branch cannot contain that target, the larger one must.
            const int large = n - small;
            const bool mandatory = small < q - 1;
            assert(small <= raw_limit && (mandatory || large <= raw_limit));
            const auto& right = mandatory ? search(q - 1, large) : raw[large];
            for (int a : raw[small]) for (int b : right) {
                if (2 * small == n && a > b) continue;
                if (height_limit && std::max(hosts[a].height, hosts[b].height) >= q - 1)
                    continue;
                auto deck = combine(hosts[a], hosts[b]);
                if (complete(deck, q)) found.push_back(save(a, b, deck));
            }
        }
        return found;
    }
    bool excludes_order13() {
        // If both daughters have at least 12 leaves, every 12-target must be
        // displayed by some daughter, by taking its 13-tip pendant extension.
        for (int n = 12; n <= 14; ++n) {
            for (int a : raw[n]) for (int b : raw[29 - n]) {
                bool covers = true;
                for (unsigned w = 0; w < required[12].size(); ++w) {
                    if (required[12][w] & ~(hosts[a].deck[w] | hosts[b].deck[w])) {
                        covers = false;
                        break;
                    }
                }
                if (covers) return false;
            }
        }
        // Otherwise, the larger daughter must be 12-universal. The matched
        // lower bound 28 forces the smaller daughter to be a single leaf.
        // All 28-tip universal daughters have height 11 (second obstruction).
        for (int host : search(12, 28)) {
            bool covers = true;
            for (auto [a, b] : interior13) {
                if (!displays_join(host, a, b)) {
                    covers = false;
                    break;
                }
            }
            if (covers) return false;
        }
        return true;
    }

};

int main(int argc, char** argv) {
    if (argc != 2 || (std::string(argv[1]) != "lower" && std::string(argv[1]) != "height")) {
        std::cerr << "Usage: enumerate lower|height\n";
        return 2;
    }
    bool bounded = std::string(argv[1]) == "height";
    Enumeration run(bounded);
    auto count = run.search(12, bounded ? 28 : 27).size();
    std::cout << (bounded ? "28 leaves, height at most 11: " : "27 leaves, all heights: ")
              << count << " universal host shapes\n";
    if (count != (bounded ? 535 : 0)) return 1;
    if (bounded) {
        if (!run.excludes_order13()) return 1;
        std::cout << "No 29-leaf root split passes the order-13 daughter tests.\n";
    }
    return 0;
}
