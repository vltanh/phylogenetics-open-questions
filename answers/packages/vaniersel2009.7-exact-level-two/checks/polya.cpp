// Exact coefficient check after multiplication by (sum x)^(degree-3).
// Each degree composition bounds all choices of recursive or individual edge sides.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using I=std::int64_t;

struct Check {
    int edges, sides, degree;
    I tested=0;
    std::vector<std::array<int,4>> triples;
    std::vector<std::array<int,3>> pairs;
    std::array<int,8> weights{};
    std::array<I,26> choose2{},choose3{};
    bool verify(int at,int remaining) {
        if (at<sides-1) {
            for (int w=0;w<=remaining;++w) {
                weights[at]=w;
                if (!verify(at+1,remaining-w)) return false;
            }
            return true;
        }
        weights[at]=remaining;
        std::array<int,8> linear{};
        for (auto [s,t,c]:pairs) linear[s]+=c*weights[t];
        I upper=0;
        for (int s=0;s<sides;++s) {
            I one_child=8312*choose3[weights[s]];
            I individual=10000*choose2[weights[s]]*linear[s];
            upper+=s<edges ? std::max(one_child,individual) : one_child;
        }
        for (auto [s,t,u,c]:triples)
            upper+=10000LL*c*weights[s]*weights[t]*weights[u];
        ++tested;
        return upper<=8312*choose3[degree];
    }
};

int main() {
    std::string name;
    int arcs,sinks,M,d,r,completed=0;
    I total=0;
    while (std::cin>>name>>arcs>>sinks>>M>>d>>r) {
        if (arcs+sinks>8 || M>25 || M<3) return 2;
        Check T; T.edges=arcs; T.sides=arcs+sinks; T.degree=M;
        for (int i=0;i<d;++i) {
            std::array<int,4> q;
            for(int &v:q) if(!(std::cin>>v)) return 2;
            T.triples.push_back(q);
        }
        for (int i=0;i<r;++i) {
            std::array<int,3> q;
            for(int &v:q) if(!(std::cin>>v)) return 2;
            T.pairs.push_back(q);
        }
        for(int a=0;a<=M;++a) {
            T.choose2[a]=a*(a-1)/2;
            T.choose3[a]=T.choose2[a]*(a-2)/3;
        }
        if (!T.verify(0,M)) return 1;
        std::cout<<name<<": degree "<<M<<", verified "<<T.tested<<" coefficients\n";
        ++completed; total+=T.tested;
    }
    return completed==4 && total==6784962 ? 0 : 2;
}
