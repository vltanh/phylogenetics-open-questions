#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string>

static_assert(std::numeric_limits<unsigned>::digits == 32);
static_assert(std::numeric_limits<unsigned char>::digits == 8);

// Record branch slots in creation order. For each current tip, store
// distances from these slots and masks for ancestry and dominance.
template<int N>
struct Inventory {
    using Byte = unsigned char;
    using Word = std::uint32_t;
    static constexpr int width = 32;
    static_assert(N * (N-1) / 2 < width);
    using Distances = std::array<Byte, width>;
    struct Line {
        Word reaches = 0;
        Word dominates = 0;
        Distances distance{};
        Line() { distance.fill(100); }
    };
    struct State {
        std::array<Line, N> lines;
        int next_slot = 0;
        std::array<std::array<Byte, N>, N> entries{};
        std::array<Byte, 2*N> events{};
    };

    static int index(Word x) {
        if (x == 0) std::abort();
        return 31 - __builtin_clz(x);
    }

    static State extend(const State& state, int k, int t, Word used, Word mask) {
        State s = state;
        s.events[2*k] = t;
        s.events[2*k+1] = mask;
        auto& birth = s.lines[k];
        birth.dominates = ~Word(0);
        bool hybrid = (mask & (mask - 1)) != 0;
        for (Word set = mask; set; set &= set-1) {
            int i = __builtin_ctz(set);
            auto& parent = s.lines[i];
            if (!(used >> i & 1)) {
                // The first use of a parent at this time subdivides its tip.
                int x = s.next_slot++;
                Word bit = Word(1) << x;
                parent.reaches |= bit;
                parent.dominates |= bit;
                for (auto& d : parent.distance) ++d;
                parent.distance[x] = 1;
                for (int j = 0; j < k; ++j) ++s.entries[i][j];
            }
            // Paths to the new tip can use any feeding slot.
            birth.reaches |= parent.reaches;
            birth.dominates &= parent.dominates;
            for (int r = 0; r < width; ++r) {
                birth.distance[r] = std::min(birth.distance[r], parent.distance[r]);
            }
        }
        if (hybrid) for (auto& d : birth.distance) ++d;
        for (int i = 0; i < k; ++i) {
            auto& prev = s.lines[i];
            auto common = prev.reaches & birth.reaches & (prev.dominates | birth.dominates);
            // Common semistrict ancestors are comparable. Later slots lie lower.
            auto r = index(common);
            s.entries[i][k] = prev.distance[r];
            s.entries[k][i] = birth.distance[r];
        }
        return s;
    }

    int min2 = 0, min3 = 0;
    std::uint64_t count = 0, emitted = 0;
    int max2 = 0, max3 = 0;

    void emit(const State& state) {
        int u = 0, v = 0;
        for (int i = 0; i < N; ++i) {
            for (int j = 0; j < N; ++j) {
                if (i == j) continue;
                int x = state.entries[i][j];
                if (x < 1 || x > 2*N) std::abort();
                u += std::abs(x - 2);
                v += std::abs(x - 3);
            }
        }
        ++count;
        max2 = std::max(max2, u);
        max3 = std::max(max3, v);
        if (u < min2 || v < min3) return;
        ++emitted;
        std::cout.write(reinterpret_cast<const char*>(state.events.data()), 2*N);
        for (int i = 0; i < N; ++i) {
            auto row = reinterpret_cast<const char*>(state.entries[i].data());
            std::cout.write(row, i);
            std::cout.write(row+i+1, N-i-1);
        }
    }

    void visit(const State& state, int k, int t, Word used, Word lo) {
        for (Word mask = lo; mask < Word(1) << t; ++mask) {
            auto child = extend(state, k, t, used, mask);
            if (k+1 == N) {
                emit(child);
            } else {
                visit(child, k+1, k+1, 0, 1);
                visit(child, k+1, t, used | mask, mask);
            }
        }
    }

    int run(int lo2, int lo3) {
        min2 = lo2;
        min3 = lo3;
        visit(State{}, 1, 1, 0, 1);
        std::cerr << count << " " << emitted << " " << max2 << " " << max3 << '\n';
        return std::cout ? 0 : 1;
    }
};

int main(int argc, char** argv) {
    if (argc != 4) return 1;
    std::ios::sync_with_stdio(false);
    int n = std::stoi(argv[1]), u = std::stoi(argv[2]), v = std::stoi(argv[3]);
    if (n == 6) return Inventory<6>().run(u, v);
    if (n == 7) return Inventory<7>().run(u, v);
    if (n == 8) return Inventory<8>().run(u, v);
    return 1;
}
