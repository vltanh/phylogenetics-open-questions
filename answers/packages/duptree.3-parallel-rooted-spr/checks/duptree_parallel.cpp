#include "rspr.hpp"

#include <cctype>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <string>

namespace {
using namespace rspr;

struct Taxa {
    std::map<std::string, int> ids;
    std::vector<std::string> names;

    int id(const std::string& name, bool add) {
        if (add) {
            auto result = ids.emplace(name, static_cast<int>(names.size()));
            if (!result.second) {
                throw std::invalid_argument("duplicate taxon in species tree: " + name);
            }
            names.push_back(name);
            return result.first->second;
        }
        auto found = ids.find(name);
        if (found == ids.end()) {
            throw std::invalid_argument("gene taxon absent from species tree: " + name);
        }
        return found->second;
    }
};

class Newick {
    const std::string& text;
    Taxa& taxa;
    bool add;
    std::size_t i = 0;
    Tree tree;

    char peek() {
        while (i < text.size() && std::isspace(static_cast<unsigned char>(text[i]))) {
            ++i;
        }
        return i < text.size() ? text[i] : '\0';
    }

    void expect(char token) {
        if (peek() != token) {
            throw std::invalid_argument(std::string("expected Newick token ") + token);
        }
        ++i;
    }

    std::string field() {
        peek();
        const auto start = i;
        while (i < text.size() && std::string("(),:;[]'").find(text[i]) == std::string::npos &&
               !std::isspace(static_cast<unsigned char>(text[i]))) {
            ++i;
        }
        return text.substr(start, i - start);
    }

    int subtree() {
        int node;
        if (peek() == '(') {
            expect('(');
            int left = subtree();
            expect(',');
            int right = subtree();
            expect(')');
            node = tree.fork(left, right);
            field();  // Internal support labels do not affect duplication counts.
        } else {
            auto label = field();
            if (label.empty()) {
                throw std::invalid_argument("expected an unquoted taxon label");
            }
            node = tree.leaf(taxa.id(label, add));
        }
        if (peek() == ':') {
            expect(':');
            if (field().empty()) {
                throw std::invalid_argument("missing branch length value");
            }
        }
        return node;
    }

public:
    Newick(const std::string& text, Taxa& taxa, bool add) : text(text), taxa(taxa), add(add) {}

    Tree parse() {
        tree.root = subtree();
        expect(';');
        if (peek() != '\0') {
            throw std::invalid_argument("unexpected text after Newick tree");
        }
        return std::move(tree);
    }
};

std::string show(const Tree& tree, int node, const Taxa& taxa) {
    auto value = tree.nodes[node];
    if (value.leaf()) {
        return taxa.names.at(value.taxon);
    }
    return "(" + show(tree, value.left, taxa) + "," + show(tree, value.right, taxa) + ")";
}

std::string read_line(std::istream& input) {
    std::string line;
    while (std::getline(input, line)) {
        if (line.find_first_not_of(" \t\r\n") != std::string::npos) {
            return line;
        }
    }
    return {};
}

Cost integer(const std::string& text) {
    if (text.empty() || text.find_first_not_of("0123456789") != std::string::npos) {
        throw std::invalid_argument("expected a nonnegative integer");
    }
    return std::stoll(text);
}

std::vector<Family> read_families(std::istream& input, Taxa& taxa) {
    std::vector<Family> families;
    Cost max_total = 0;
    for (auto line = read_line(input); !line.empty(); line = read_line(input)) {
        Cost weight = 1;
        auto tab = line.find('\t');
        if (tab != std::string::npos &&
            line.substr(0, tab).find_first_not_of("0123456789") == std::string::npos && tab > 0) {
            weight = integer(line.substr(0, tab));
            line = line.substr(tab + 1);
        }
        auto gene = Newick(line, taxa, false).parse();
        auto count = static_cast<Cost>(gene.nodes.size() / 2);
        if (count > 0 && weight > (std::numeric_limits<Cost>::max() - max_total) / count) {
            throw std::overflow_error("weighted duplication bound exceeds 64-bit capacity");
        }
        max_total += weight * count;
        families.push_back({std::move(gene), weight});
    }
    if (families.empty()) {
        throw std::invalid_argument("gene file has no trees");
    }
    return families;
}
}  // namespace

int main(int argc, char** argv) {
    if (argc != 4 && argc != 5) {
        std::cerr << "usage: duptree_parallel WORKERS SPECIES.newick GENES.newick [PLATEAU_LIMIT]\n";
        return 2;
    }
    try {
        auto worker_count = integer(argv[1]);
        if (worker_count < 1 || worker_count > std::numeric_limits<int>::max()) {
            throw std::invalid_argument("worker count out of range");
        }
        std::ifstream species_file(argv[2]), gene_file(argv[3]);
        if (!species_file || !gene_file) {
            throw std::runtime_error("cannot read input file");
        }
        Taxa taxa;
        auto species = Newick(read_line(species_file), taxa, true).parse();
        if (!read_line(species_file).empty()) {
            throw std::invalid_argument("species file must contain a single tree");
        }
        auto families = read_families(gene_file, taxa);
        const auto workers = static_cast<int>(worker_count);
        std::size_t improvements = 0;
        if (argc == 5) {
            auto limit = integer(argv[4]);
            if (limit < 1) {
                throw std::invalid_argument("plateau limit must be positive");
            }
            auto result = plateau_descent(species, families, workers, static_cast<std::size_t>(limit));
            improvements = result.improvements;
            std::cerr << "scored plateau states " << result.visited << '\n';
            std::cerr << "final plateau truncated " << (result.final_plateau_truncated ? "yes" : "no") << '\n';
        } else {
            improvements = descend(species, families, workers).size();
        }
        std::cout << show(species, species.root, taxa) << ";\n";
        std::cerr << "score " << direct_score(species, families) << '\n';
        std::cerr << "strict improvements " << improvements << '\n';
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
