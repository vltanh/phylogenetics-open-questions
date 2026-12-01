// Exact full-input triplet count from precomputed generator switching coefficients.
// Input is the table emitted by generators.py. The parameters are k and maximum n.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <vector>
using Score = long long;
using std::vector;

struct Generator {
    int edge_count, sink_count;
    vector<std::array<int,4>> triple;
    vector<std::array<int,3>> repeated;
};

Score choose2(Score x) { return x*(x-1)/2; }
Score choose3(Score x) { return x*(x-1)*(x-2)/6; }

struct Evaluate {
    const Generator &gen;
    const vector<Score> &bonus;
    const vector<vector<Score>> &knapsack;
    int n, m;
    vector<int> weight, linear;
    Score &best;
    vector<int> &best_weights;

    void partitions(int at, int left) {
        if (at==m) {
            if (left) return;
            Score value=0;
            std::fill(linear.begin(),linear.end(),0);
            for (auto [s,t,w] : gen.repeated)
                if (weight[s]>=2) linear[s] += w*weight[t];
            for (int s=0;s<m;++s) {
                if (s<gen.edge_count)
                    value+=linear[s]*choose2(weight[s])+knapsack[linear[s]][weight[s]];
                else
                    value+=bonus[weight[s]];
            }
            for (auto [s,t,u,w] : gen.triple)
                value+=Score(w)*weight[s]*weight[t]*weight[u];
            if (value>best) { best=value; best_weights=weight; }
            return;
        }
        int min_after=std::min(m-at-1,gen.sink_count);
        int low=at<gen.edge_count ? 0 : 1;
        int high=left-min_after;
        if (at>=gen.edge_count) high=std::min(high,n-1);
        if (at==m-1) low=std::max(low,left);
        for (int w=low;w<=high;++w) {
            weight[at]=w;
            partitions(at+1,left-w);
        }
    }
};

int main(int argc,char** argv) {
    if (argc!=3 && argc!=4) return 2;
    std::ofstream trace;
    if (argc==4) { trace.open(argv[3]); if (!trace) return 2; }
    int limit=std::atoi(argv[1]), bound=std::atoi(argv[2]);
    if (limit<1 || bound<3 || bound>100000) return 2;
    vector<Generator> generators;
    int k,arcs,sinks,d,r;
    while (std::cin>>k>>arcs>>sinks>>d>>r) {
        Generator g{arcs,sinks,{},{}};
        for(int i=0;i<d;++i) {
            std::array<int,4> q;
            for(int &x:q) std::cin>>x;
            g.triple.push_back(q);
        }
        for(int i=0;i<r;++i) {
            std::array<int,3> q;
            for(int &x:q) std::cin>>x;
            g.repeated.push_back(q);
        }
        if (k<=limit) generators.push_back(g);
    }
    vector<Score> bonus(bound+1,0);
    std::cout<<"level,taxa,displayed,total\n";
    for(int n=3;n<=bound;++n) {
        vector<vector<Score>> dp(2*n+1,vector<Score>(n+1,0));
        for(int L=0;L<=2*n;++L)
            for(int t=1;t<=n;++t) {
                // Using t individual leaves always attains zero in this transformed score.
                for(int a=1;a<=std::min(t,n-1);++a)
                    dp[L][t]=std::max(dp[L][t],dp[L][t-a]+bonus[a]-L*choose2(a));
            }
        Score best=0;
        int split=1, top=-1, index=-1;
        vector<int> weights;
        for(int a=1;a<n;++a) {
            Score val=bonus[a]+bonus[n-a];
            if (val>best) { best=val; split=a; }
        }
        for(auto &g:generators) {
            int m=g.edge_count+g.sink_count;
            ++index;
            Score prior=best;
            Evaluate e{g,bonus,dp,n,m,vector<int>(m),vector<int>(m),best,weights};
            e.partitions(0,n);
            if (best>prior) top=index;
        }
        if (trace.is_open()) {
            trace<<n<<' '<<top;
            if (top<0) trace<<' '<<split;
            else {
                auto &g=generators[top];
                vector<int> linear(weights.size());
                for(auto [s,t,c]:g.repeated) linear[s]+=c*weights[t];
                for(int s=0;s<int(weights.size());++s) {
                    vector<int> parts;
                    int left=weights[s], L=linear[s];
                    if (s>=g.edge_count) { parts.push_back(left); left=0; }
                    while (left) {
                        int a=1;
                        while (a<=std::min(left,n-1) &&
                               dp[L][left]!=dp[L][left-a]+bonus[a]-L*choose2(a)) ++a;
                        if (a>std::min(left,n-1)) return 3;
                        parts.push_back(a); left-=a;
                    }
                    trace<<' '<<parts.size();
                    for (int a:parts) trace<<' '<<a;
                }
            }
            trace<<'\n';
        }
        bonus[n]=best;
        std::cout<<limit<<','<<n<<','<<choose3(n)+best<<','<<3*choose3(n)<<std::endl;
    }
}
