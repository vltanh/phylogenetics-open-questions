#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <queue>
#include <vector>
using namespace std;
using Edge=pair<int,int>;
struct Checker {
    int n;
    vector<vector<int>> hostDistances;
    vector<array<int,3>> triples;
    vector<array<int,4>> quartets;
    vector<array<int,4>> quartetFaces;
    vector<vector<int>> byMax;
    vector<vector<int>> addedQuartet;
    vector<vector<int>> hostPartner;
    vector<Edge> answer;
    uint64_t visits=0;
    vector<vector<int>> distances(int leaves,const vector<Edge>& edges){
        vector<vector<int>> adj(2*n);
        for(auto [u,v]:edges){adj[u].push_back(v);adj[v].push_back(u);}
        vector<vector<int>> ds(leaves,vector<int>(2*n,-1));
        for(int a=0;a<leaves;a++){
            vector<int> q{a};ds[a][a]=0;
            for(size_t i=0;i<q.size();i++)
                for(int y:adj[q[i]])if(ds[a][y]<0){ds[a][y]=ds[a][q[i]]+1;q.push_back(y);}
        }
        return ds;
    }
    static int minimum(int x,int y,int z){return x<y && x<z?0:y<z?1:2;}
    Checker(int size,const vector<Edge>& host):n(size){
        hostDistances=distances(n,host);
        vector<int> tid(n*n*n,-1);
        auto idx=[&](int a,int b,int c){return (a*n+b)*n+c;};
        for(int c=2;c<n;c++)for(int b=1;b<c;b++)for(int a=0;a<b;a++){
            tid[idx(a,b,c)]=triples.size();triples.push_back({a,b,c});
        }
        byMax.resize(n);
        addedQuartet.assign(n,vector<int>(triples.size(),-1));
        hostPartner.assign(n,vector<int>(triples.size(),-1));
        for(int v=3;v<n;v++)for(size_t t=0;t<triples.size();t++){
            auto [a,b,c]=triples[t];if(c>=v)continue;
            auto &d=hostDistances;
            int partner=minimum(d[v][a]+d[b][c],d[v][b]+d[a][c],d[v][c]+d[a][b]);
            hostPartner[v][t]=partner;addedQuartet[v][t]=quartets.size();
            quartets.push_back({a,b,c,v});
            quartetFaces.push_back({int(t),tid[idx(a,b,v)],tid[idx(a,c,v)],tid[idx(b,c,v)]});
        }
    }
    bool extend(int leaf,const vector<Edge>& edges,const vector<int>& agreed){
        visits++;
        if(leaf==n){answer=edges;return true;}
        if(edges.size()>63)throw runtime_error("edge masks support up to 33 taxa");
        auto ds=distances(leaf,edges);
        vector<uint64_t> matches(triples.size(),0);
        vector<vector<int>> midpoint(edges.size(),vector<int>(leaf));
        for(size_t i=0;i<edges.size();i++){
            auto [x,y]=edges[i];
            for(int a=0;a<leaf;a++)midpoint[i][a]=min(ds[a][x],ds[a][y]);
        }
        size_t ts=0;
        while(ts<triples.size() && triples[ts][2]<leaf)ts++;
        for(size_t t=0;t<ts;t++){
            auto [a,b,c]=triples[t];
            for(size_t i=0;i<edges.size();i++){
                auto &m=midpoint[i];
                if(minimum(m[a]+ds[b][c],m[b]+ds[a][c],m[c]+ds[a][b])==hostPartner[leaf][t])
                    matches[t]|=uint64_t(1)<<i;
            }
        }
        uint64_t forbidden=0;
        for(auto q:agreed){
            auto [a,b,c,d]=quartetFaces[q];
            forbidden|=matches[a]&matches[b]&matches[c]&matches[d];
        }
        for(size_t i=0;i<edges.size();i++)if(!(forbidden>>i & 1u)){
            auto [x,y]=edges[i];int inner=n+leaf-2;
            vector<Edge> copy=edges;copy[i]={x,inner};copy.push_back({y,inner});copy.push_back({leaf,inner});
            vector<int> extra=agreed;
            for(size_t t=0;t<ts;t++)if(matches[t]>>i & 1u)extra.push_back(addedQuartet[leaf][t]);
            if(extend(leaf+1,copy,extra))return true;
        }
        return false;
    }
};
int main(){
    int n;
    while(cin>>n){
        vector<Edge> host;
        for(int i=0;i<2*n-3;i++){
            int a,b;cin>>a>>b;if(a<0)a=n+(-a-1);if(b<0)b=n+(-b-1);
            host.push_back({a,b});
        }
        Checker c(n,host);
        bool avoid=c.extend(3,{{0,n},{1,n},{2,n}},{});
        cout<<(avoid?"avoid":"universal")<<" "<<c.visits;
        if(avoid)for(auto [a,b]:c.answer)cout<<" "<<a<<" "<<b;
        cout<<endl;
    }
}
