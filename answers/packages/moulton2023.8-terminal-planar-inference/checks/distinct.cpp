// Exact terminal-planar ordering for distinct, unweighted positive triplets.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <vector>

int main() {
    std::set<std::tuple<int,int,int>> observations;
    std::set<int> labels;
    int a, b, c;
    while (std::cin >> a) {
        if (!(std::cin >> b >> c) || a == b || b == c || a == c) return 2;
        observations.emplace(std::min(a,b),std::max(a,b),c);
        labels.insert({a,b,c});
    }
    if (!std::cin.eof() || labels.empty() || labels.size()>22) {
        std::cerr << "Use 1 to 22 observed labels; each line holds one integer triplet.\n";
        return 2;
    }
    std::vector<int> name(labels.begin(),labels.end());
    const int n = name.size();
    const unsigned states = 1u<<n;
    std::map<int,int> id;
    for (int i=0; i<n; ++i) id[name[i]] = i;
    std::vector<std::vector<unsigned>> adj(n,std::vector<unsigned>(n));
    for (auto [x,y,z]:observations) {
        adj[id[z]][id[x]] |= 1u<<id[y];
        adj[id[z]][id[y]] |= 1u<<id[x];
    }
    // Each cell counts at most n^2/4 cut edges (at most 121 at this cap).
    std::vector<std::vector<std::uint8_t>> cut(n,std::vector<std::uint8_t>(states));
    for (int out=0; out<n; ++out) {
        for (unsigned s=1; s<states; ++s) {
            const unsigned previous = s & (s-1);
            const unsigned v = std::countr_zero(s);
            const unsigned neighbors = adj[out][v];
            cut[out][s] = cut[out][previous] + std::popcount(neighbors)
                - 2*std::popcount(neighbors & previous);
        }
    }
    std::vector<unsigned> dp(states);
    std::vector<int> last(states,-1);
    for (unsigned s=1; s<states; ++s) {
        dp[s] = observations.size()+1;
        for (unsigned todo=s; todo; todo &= todo-1) {
            const unsigned v = std::countr_zero(todo);
            const unsigned previous = s^(1u<<v);
            const unsigned loss = dp[previous] + cut[v][previous];
            if (loss < dp[s]) {
                dp[s] = loss;
                last[s] = v;
            }
        }
    }
    std::vector<int> order;
    for (unsigned s=states-1; s; s ^= 1u<<last[s]) order.push_back(name[last[s]]);
    std::reverse(order.begin(),order.end());
    std::map<int,int> position;
    for (int i=0; i<n; ++i) position[order[i]]=i;
    unsigned score=0;
    for (auto [x,y,z]:observations)
        score += (position[x] < position[z]) == (position[y] < position[z]);
    if (score+dp.back()!=observations.size()) return 1;
    std::cout << score << "/" << observations.size() << '\n';
    for (auto x:order) std::cout << x << ' ';
    std::cout << '\n';
}
