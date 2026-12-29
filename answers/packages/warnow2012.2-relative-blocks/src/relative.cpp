// Alignment-free neighbor joining for binary words in FASTA format.
#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using Count = std::int64_t;
using Word = std::vector<Count>;

struct Data {
    std::vector<Word> blocks;
    std::vector<std::string> labels;
    std::vector<std::size_t> lengths;
    std::size_t bins = 0;

    void add(const std::string& name, const std::string& word) {
        if (name.empty() || name.find_first_not_of(
                "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_.-") != std::string::npos)
            throw std::invalid_argument("invalid taxon label");
        auto n = word.size();
        if (n > std::size_t(std::numeric_limits<Count>::max()))
            throw std::invalid_argument("word too long");
        auto b = n ? std::size_t(1) << (49*(std::bit_width(n)-1)/100) : std::size_t(1);
        if (!bins) bins = b;
        while (bins > b) {
            bins /= 2;
            for (auto& row : blocks) {
                for (std::size_t j = 0; j < bins; ++j)
                    row[j] = row[2*j] + row[2*j+1];
                row.resize(bins);
            }
        }
        blocks.emplace_back(bins, 0);
        std::size_t p = 0;
        for (std::size_t j = 1; j <= bins; ++j) {
            auto end = (n/bins)*j + (n%bins)*j/bins;
            while (p < end) {
                char s = word[p++];
                if (s != '0' && s != '1') throw std::invalid_argument("expected 0 or 1");
                blocks.back()[j-1] += s == '1' ? 1 : -1;
            }
        }
        labels.push_back(name);
        lengths.push_back(n);
    }

    void read() {
        std::string line, name, word;
        bool active = false;
        while (std::getline(std::cin, line)) {
            if (!line.empty() && line.back() == '\r') line.pop_back();
            if (line.empty()) continue;
            if (line.front() == '>') {
                if (active) add(name, word);
                name = line.substr(1);
                word.clear();
                active = true;
            } else {
                if (!active) throw std::invalid_argument("missing FASTA header");
                word += line;
            }
        }
        if (active) add(name, word);
        if (std::set<std::string>(labels.begin(), labels.end()).size() != labels.size() ||
            labels.size() < 3) throw std::invalid_argument("need distinct taxa, at least three");
    }
};

std::string infer(const Data& data) {
    auto names = data.labels;
    auto n = names.size();
    std::vector<double> energy(n);
    std::vector<std::size_t> order(n);
    std::iota(order.begin(), order.end(), 0);
    std::sort(order.begin(), order.end(), [&](auto i, auto j) {return names[i] < names[j];});
    for (std::size_t i = 0; i < n; ++i) {
        names[i] = data.labels[order[i]];
        for (auto a : data.blocks[order[i]]) energy[i] += double(a)*a;
    }
    std::vector<std::vector<double>> d(n, std::vector<double>(n));
    std::size_t clipped = 0;
    for (std::size_t i = 0; i < n; ++i) {
        for (std::size_t j = 0; j < i; ++j) {
            double dot = 0;
            for (std::size_t k = 0; k < data.bins; ++k)
                dot += double(data.blocks[order[i]][k]) * double(data.blocks[order[j]][k]);
            double scale = std::sqrt(double(data.lengths[order[i]]) * double(data.lengths[order[j]]));
            if (scale == 0) continue;
            double norm = std::sqrt(energy[i] * energy[j]);
            double q = norm > 0 ? dot/norm : 0;
            if (q < 1.0/scale || q > 1) ++clipped;
            d[i][j] = d[j][i] = -std::log(std::clamp(q, 1.0/scale, 1.0));
        }
    }
    std::cerr << "taxa " << n << " bins " << data.bins << " clipped " << clipped << '\n';
    std::vector<double> row(n);
    while (n > 3) {
        for (std::size_t i = 0; i < n; ++i)
            row[i] = std::accumulate(d[i].begin(), d[i].begin()+n, 0.0);
        std::size_t a = 0, b = 1;
        double best = std::numeric_limits<double>::infinity();
        for (std::size_t j = 1; j < n; ++j) {
            for (std::size_t i = 0; i < j; ++i) {
                double value = (n-2)*d[j][i] - row[i] - row[j];
                if (value < best) { a = i; b = j; best = value; }
            }
        }
        names[a] = "(" + names[a] + "," + names[b] + ")";
        for (std::size_t i = 0; i < n; ++i)
            if (i != a && i != b)
                d[a][i] = d[i][a] = (d[a][i]+d[b][i]-d[a][b])/2;
        --n;
        std::swap(names[b],names[n]);
        std::swap(d[b],d[n]);
        for (std::size_t i = 0; i < n; ++i) std::swap(d[i][b],d[i][n]);
    }
    return "(" + names[0] + "," + names[1] + "," + names[2] + ");";
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    try {
        Data data;
        data.read();
        std::cout << infer(data) << '\n';
        return !std::cout;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
