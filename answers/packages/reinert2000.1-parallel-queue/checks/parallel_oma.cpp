#include <algorithm>
#include <array>
#include <chrono>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <queue>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>
#include <omp.h>

using Score = std::int64_t;
using State = std::uint64_t;
using Mask = unsigned;
using Priority = std::pair<Score, unsigned>;
constexpr Score infinity = Score{1} << 61;
constexpr State no_parent = std::numeric_limits<State>::max();
constexpr Priority no_priority = {infinity, std::numeric_limits<unsigned>::max()};
constexpr unsigned max_rows = 16;
using Coordinates = std::array<unsigned, max_rows>;

unsigned parse_unsigned(const std::string& token) {
    unsigned number;
    const auto end = token.data() + token.size();
    const auto parsed = std::from_chars(token.data(), end, number);
    if (parsed.ec != std::errc{} || parsed.ptr != end) {
        throw std::runtime_error("invalid unsigned integer: " + token);
    }
    return number;
}

struct PairTable {
    unsigned first, second, stride;
    Score weight;
    std::vector<std::array<Score, 3>> costs;

    std::size_t cell(unsigned x, unsigned y) const {
        return static_cast<std::size_t>(x) * stride + y;
    }

    unsigned projection(Mask mask) const {
        return ((mask >> first) & 1U) | (((mask >> second) & 1U) << 1U);
    }
};

struct Problem {
    unsigned rows;
    Score opening;
    std::vector<std::string> words;
    std::vector<Score> matrix;
    std::vector<PairTable> pairs;
    unsigned alphabet_size;
    Coordinates lengths{};
    std::array<State, max_rows> strides{};
    State grid_size = 1;
    Mask mask_limit;
    unsigned total_length = 0;

    Problem(std::istream& in, bool has_incumbent_tail) {
        std::string alphabet, row_count;
        if (!(in >> row_count >> opening >> alphabet) || (rows = parse_unsigned(row_count)) < 2 ||
            rows > max_rows ||
            opening < 0 || opening >= infinity || alphabet.empty() ||
            alphabet.size() > 90 || alphabet.find('-') != std::string::npos) {
            throw std::runtime_error("expected 2–16 rows, a nonnegative opening surcharge, and a gap-free alphabet");
        }
        std::array<unsigned, 256> codes{};
        for (unsigned i = 0; i < alphabet.size(); ++i) {
            auto& code = codes[static_cast<unsigned char>(alphabet[i])];
            if (code != 0) {
                throw std::runtime_error("repeated alphabet symbol");
            }
            code = i + 1;
        }
        alphabet_size = static_cast<unsigned>(alphabet.size()) + 1;
        matrix.resize(alphabet_size * alphabet_size);
        Score max_cost = 0;
        for (auto& cost : matrix) {
            if (!(in >> cost) || cost <= -infinity || cost >= infinity) {
                throw std::runtime_error("invalid replacement matrix entry");
            }
            max_cost = std::max(max_cost, std::abs(cost));
        }
        if (matrix.front() != 0) {
            throw std::runtime_error("the gap-gap replacement cost must be zero");
        }

        words.resize(rows);
        mask_limit = 1U << rows;
        for (unsigned row = 0; row < rows; ++row) {
            auto& word = words[row];
            if (!(in >> word)) {
                throw std::runtime_error("missing sequence");
            }
            if (word == "-") {
                word.clear();
            }
            if (word.size() > 1000000U - total_length) {
                throw std::runtime_error("total input length exceeds this reference implementation's limit");
            }
            for (auto& ch : word) {
                const auto code = codes[static_cast<unsigned char>(ch)];
                if (code == 0) {
                    throw std::runtime_error("sequence symbol absent from the supplied alphabet");
                }
                ch = static_cast<char>(code);
            }
            lengths[row] = static_cast<unsigned>(word.size());
            total_length += lengths[row];
            strides[row] = grid_size;
            if ((no_parent / mask_limit) / (lengths[row] + 1) < grid_size) {
                throw std::runtime_error("alignment grid does not fit the 64-bit state encoding");
            }
            grid_size *= lengths[row] + 1;
        }

        __int128 total_weight = 0;
        for (unsigned first = 0; first < rows; ++first) {
            for (unsigned second = first + 1; second < rows; ++second) {
                Score weight;
                if (!(in >> weight) || weight < 0 || weight >= infinity) {
                    throw std::runtime_error("missing or invalid nonnegative pair weight");
                }
                total_weight += weight;
                if (weight != 0) {
                    pairs.push_back({first, second, lengths[second] + 1, weight, {}});
                }
            }
        }
        std::string extra;
        if (!has_incumbent_tail && in >> extra) {
            throw std::runtime_error("unexpected fields after the pair weights");
        }
        const __int128 step_bound = static_cast<__int128>(max_cost) + opening;
        if (3 * (static_cast<__int128>(total_length) + 1) * std::max<__int128>(1, total_weight) >=
            infinity / std::max<__int128>(1, step_bound)) {
            throw std::runtime_error("score computation may overflow");
        }
    }

    Score replacement(unsigned a, unsigned b) const {
        return matrix[a * alphabet_size + b];
    }

    void prepare(int workers) {
        for (auto& pair : pairs) {
            pair.costs.resize((words[pair.first].size() + 1) * (words[pair.second].size() + 1));
        }
#pragma omp parallel for num_threads(workers) schedule(dynamic)
        for (std::size_t i = 0; i < pairs.size(); ++i) {
            auto& pair = pairs[i];
            const auto& a = words[pair.first];
            const auto& b = words[pair.second];
            for (unsigned x = static_cast<unsigned>(a.size()) + 1; x-- > 0;) {
                for (unsigned y = static_cast<unsigned>(b.size()) + 1; y-- > 0;) {
                    if (x == a.size() && y == b.size()) {
                        continue;
                    }
                    const Score along_a = x < a.size()
                        ? replacement(a[x], 0) + pair.costs[pair.cell(x + 1, y)][1] : infinity;
                    const Score along_b = y < b.size()
                        ? replacement(0, b[y]) + pair.costs[pair.cell(x, y + 1)][2] : infinity;
                    const Score diagonal = x < a.size() && y < b.size()
                        ? replacement(a[x], b[y]) + pair.costs[pair.cell(x + 1, y + 1)][0] : infinity;
                    for (unsigned previous = 0; previous <= 2; ++previous) {
                        pair.costs[pair.cell(x, y)][previous] = std::min({
                            along_a + (previous == 1 ? 0 : opening),
                            along_b + (previous == 2 ? 0 : opening),
                            diagonal,
                        });
                    }
                }
            }
        }
    }

    Score lower(const Coordinates& positions, Mask previous) const {
        Score result = 0;
        for (const auto& pair : pairs) {
            const auto old = pair.projection(previous);
            const auto position = pair.cell(positions[pair.first], positions[pair.second]);
            result += pair.weight * pair.costs[position][old == 3 ? 0 : old];
        }
        return result;
    }

    Score step(const Coordinates& positions, Mask previous, Mask next) const {
        Score result = 0;
        for (const auto& pair : pairs) {
            const unsigned use = pair.projection(next);
            const auto a = (use & 1U) ? words[pair.first][positions[pair.first]] : 0;
            const auto b = (use & 2U) ? words[pair.second][positions[pair.second]] : 0;
            const bool opens = (use == 1 || use == 2) && pair.projection(previous) != use;
            result += pair.weight * (replacement(a, b) + (opens ? opening : 0));
        }
        return result;
    }

    Score score_alignment(const std::vector<Mask>& columns) const {
        Coordinates positions{};
        Mask previous = 0;
        Score score = 0;
        for (Mask column : columns) {
            if (column == 0 || column >= mask_limit) {
                throw std::runtime_error("invalid alignment column mask");
            }
            for (unsigned row = 0; row < rows; ++row) {
                if ((column & (1U << row)) && positions[row] == lengths[row]) {
                    throw std::runtime_error("incumbent consumes too many symbols");
                }
            }
            score += step(positions, previous, column);
            for (unsigned row = 0; row < rows; ++row) {
                positions[row] += (column >> row) & 1U;
            }
            previous = column;
        }
        if (positions != lengths) {
            throw std::runtime_error("incumbent must consume every sequence");
        }
        return score;
    }

    Coordinates locate(State state) const {
        Coordinates positions{};
        State grid = state / mask_limit;
        for (unsigned row = 0; row < rows; ++row) {
            positions[row] = static_cast<unsigned>(grid % (lengths[row] + 1));
            grid /= lengths[row] + 1;
        }
        return positions;
    }
};

struct Label {
    Score cost;
    State parent;

    bool operator<(const Label& other) const {
        return std::tie(cost, parent) < std::tie(other.cost, other.parent);
    }
};

struct Entry {
    Priority priority;
    State state;
    Score cost;

    bool operator>(const Entry& other) const {
        return std::tie(priority, state, cost) > std::tie(other.priority, other.state, other.cost);
    }
};

struct Arrival {
    Entry entry;
    State parent;
};

struct Shard {
    std::priority_queue<Entry, std::vector<Entry>, std::greater<Entry>> heap;
    std::unordered_map<State, Label> records;

    void push(const Arrival& arrival) {
        const auto& entry = arrival.entry;
        const Label candidate{entry.cost, arrival.parent};
        auto [where, inserted] = records.try_emplace(entry.state, candidate);
        if (inserted) {
            heap.push(entry);
        } else if (candidate < where->second) {
            if (candidate.cost < where->second.cost) {
                heap.push(entry);
            }
            where->second = candidate;
        }
    }

    Priority minimum() {
        while (!heap.empty()) {
            const auto& top = heap.top();
            if (records.at(top.state).cost == top.cost) {
                return top.priority;
            }
            heap.pop();
        }
        return no_priority;
    }
};

unsigned owner(State state, unsigned workers) {
    state = (state ^ (state >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    state = (state ^ (state >> 27)) * UINT64_C(0x94d049bb133111eb);
    return static_cast<unsigned>((state ^ (state >> 31)) % workers);
}

struct Result {
    Score score;
    std::vector<Mask> alignment;
    std::uint64_t expanded;
    std::uint64_t rounds;
    std::uint64_t widest;
};

Result solve(Problem& problem, unsigned workers, Score bound) {
    std::vector<Shard> shards(workers);
    std::vector<Priority> minima(workers);
    std::vector<State> goals(workers);
    std::vector<std::uint64_t> expanded_this_round(workers);
    using Mailbox = std::vector<Arrival>;
    std::vector<std::vector<Mailbox>> outgoing(workers, std::vector<Mailbox>(workers));
    shards[owner(0, workers)].push({{{problem.lower({}, 0), 0}, 0, 0}, no_parent});

    std::uint64_t expanded = 0;
    std::uint64_t rounds = 0;
    std::uint64_t widest = 0;
    for (;;) {
#pragma omp parallel for num_threads(workers)
        for (unsigned shard = 0; shard < workers; ++shard) {
            minima[shard] = shards[shard].minimum();
        }
        const auto frontier = *std::min_element(minima.begin(), minima.end());
        if (frontier == no_priority || frontier.first > bound) {
            throw std::logic_error("no goal under the verified feasible bound");
        }
        ++rounds;

#pragma omp parallel for num_threads(workers)
        for (unsigned shard = 0; shard < workers; ++shard) {
            auto& queue = shards[shard];
            goals[shard] = no_parent;
            expanded_this_round[shard] = 0;
            while (queue.minimum() == frontier) {
                const auto current = queue.heap.top();
                queue.heap.pop();
                if (frontier.second == problem.total_length) {
                    goals[shard] = std::min(goals[shard], current.state);
                    continue;
                }
                ++expanded_this_round[shard];
                const auto positions = problem.locate(current.state);
                Mask available = 0;
                for (unsigned row = 0; row < problem.rows; ++row) {
                    if (positions[row] < problem.lengths[row]) {
                        available |= (1U << row);
                    }
                }
                const Mask previous = static_cast<Mask>(current.state % problem.mask_limit);
                for (Mask next = available; next; next = (next - 1) & available) {
                    auto destination = positions;
                    auto grid = current.state / problem.mask_limit;
                    unsigned rank = frontier.second;
                    for (unsigned row = 0; row < problem.rows; ++row) {
                        if (next & (1U << row)) {
                            ++destination[row];
                            grid += problem.strides[row];
                            ++rank;
                        }
                    }
                    const Score cost = current.cost + problem.step(positions, previous, next);
                    const Score estimate = cost + problem.lower(destination, next);
                    if (estimate <= bound) {
                        const State state = grid * problem.mask_limit + next;
                        outgoing[shard][owner(state, workers)].push_back({
                            {{estimate, rank}, state, cost}, current.state,
                        });
                    }
                }
            }
        }
        const auto goal = *std::min_element(goals.begin(), goals.end());
        if (goal != no_parent) {
            std::vector<Mask> alignment;
            for (State cursor = goal; cursor != 0;) {
                alignment.push_back(static_cast<Mask>(cursor % problem.mask_limit));
                cursor = shards[owner(cursor, workers)].records.at(cursor).parent;
            }
            std::reverse(alignment.begin(), alignment.end());
            if (problem.score_alignment(alignment) != frontier.first) {
                throw std::logic_error("traceback score disagrees with settled goal");
            }
            return {frontier.first, std::move(alignment), expanded, rounds, widest};
        }

        std::uint64_t width = 0;
        for (auto count : expanded_this_round) {
            width += count;
        }
        expanded += width;
        widest = std::max(widest, width);

#pragma omp parallel for num_threads(workers)
        for (unsigned shard = 0; shard < workers; ++shard) {
            std::unordered_map<State, Arrival> arrivals;
            for (auto& sender : outgoing) {
                auto& messages = sender[shard];
                for (const auto& message : messages) {
                    auto [where, inserted] = arrivals.try_emplace(message.entry.state, message);
                    if (!inserted &&
                        Label{message.entry.cost, message.parent} <
                        Label{where->second.entry.cost, where->second.parent}) {
                        where->second = message;
                    }
                }
                messages.clear();
            }
            for (const auto& [state, arrival] : arrivals) {
                shards[shard].push(arrival);
            }
        }
    }
}

std::vector<Mask> read_alignment(std::istream& input) {
    std::vector<Mask> columns;
    std::string token;
    while (input >> token) {
        columns.push_back(parse_unsigned(token));
    }
    if (!input.eof()) {
        throw std::runtime_error("invalid incumbent mask token");
    }
    return columns;
}

int main(int argc, char** argv) {
    try {
        if (argc < 2 || argc > 3) {
            throw std::runtime_error("usage: parallel_oma WORKERS [MASK_FILE|--stdin-incumbent] < PROBLEM");
        }
        const auto workers = parse_unsigned(argv[1]);
        if (workers < 1 || workers > 64) {
            throw std::runtime_error("expected 1–64 workers");
        }
        const bool incumbent_tail = argc == 3 && std::string(argv[2]) == "--stdin-incumbent";
        Problem problem(std::cin, incumbent_tail);
        Score bound = infinity;
        if (incumbent_tail) {
            bound = problem.score_alignment(read_alignment(std::cin));
        } else if (argc == 3) {
            std::ifstream file(argv[2]);
            if (!file) {
                throw std::runtime_error("cannot read incumbent file");
            }
            bound = problem.score_alignment(read_alignment(file));
        }
        const auto start = std::chrono::steady_clock::now();
        problem.prepare(static_cast<int>(workers));
        const auto prepared = std::chrono::steady_clock::now();
        const auto result = solve(problem, static_cast<unsigned>(workers), bound);
        const auto finished = std::chrono::steady_clock::now();
        if (std::getenv("OMA_TIMING")) {
            using Seconds = std::chrono::duration<double>;
            std::cerr << Seconds(prepared - start).count() << ' '
                      << Seconds(finished - prepared).count() << '\n';
        }
        std::cout << result.score << '\n';
        for (const auto mask : result.alignment) {
            std::cout << mask << ' ';
        }
        std::cout << '\n' << result.expanded << ' ' << result.rounds << ' ' << result.widest << '\n';
        return 0;
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
