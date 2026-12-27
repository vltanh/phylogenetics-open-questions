#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Shape = array<uint8_t,8>;
using Chain = array<uint32_t,6>;
struct Child { uint32_t state; bool retic; };
class Search {
    int n, cap, ranks;
    vector<Shape> states;
    vector<vector<Child>> next;
    unordered_map<uint64_t,uint32_t> ids;
    vector<Chain> chains;
    vector<uint8_t> tree;
    vector<vector<uint32_t>> incidence, orders, boundaries;
    vector<uint32_t> trees, sources;
    uint32_t state_id(Shape s, int len) {
        sort(s.begin(),s.begin()+len);
        uint64_t code=0;
        for(int i=0;i<len;i++) code|=uint64_t(s[i])<<(8*i);
        auto [it,inserted]=ids.emplace(code,states.size());
        if(inserted){ states.push_back(s); next.emplace_back(); }
        return it->second;
    }
    void outgoing(uint32_t id,int len) {
        if(!next[id].empty()) return;
        Shape s=states[id];
        vector<Child> row;
        for(int a=0;a<len;a++) for(int b=0;b<a;b++){
            Shape out{}; int j=0;
            for(int k=0;k<len;k++)if(k!=a&&k!=b)out[j++]=s[k];
            out[j++]=s[a]|s[b];
            row.push_back({state_id(out,len-1),false});
        }
        for(int a=0;a<len;a++) for(int b=0;b<a;b++) for(int c=0;c<b;c++){
            const int v[3]={a,b,c};
            for(int m=0;m<3;m++){
                Shape out{}; int j=0;
                for(int k=0;k<len;k++)if(k!=a&&k!=b&&k!=c)out[j++]=s[k];
                out[j++]=s[v[m]]|s[v[(m+1)%3]];
                out[j++]=s[v[m]]|s[v[(m+2)%3]];
                row.push_back({state_id(out,len-1),true});
            }
        }
        next[id]=move(row);
    }
    void generate(uint32_t id,int active,int retics,Chain& path){
        if(active==2){
            if(retics==0)trees.push_back(chains.size());
            tree.push_back(retics==0); chains.push_back(path); return;
        }
        outgoing(id,active);
        size_t len=next[id].size();
        for(size_t j=0;j<len;j++){
            auto c=next[id][j];
            if(retics+c.retic>cap)continue;
            path[n-active]=c.state;
            generate(c.state,active-1,retics+c.retic,path);
        }
    }
    string shape(uint32_t idx){
        unordered_map<int,string> labels;
        vector<int> current;
        for(int i=0;i<n;i++){current.push_back(1<<i);labels[1<<i]="x";}
        for(int i=0;i<n-1;i++){
            vector<int> after;
            if(i<ranks){auto s=states[chains[idx][i]];for(int j=0;j<n-i-1;j++)after.push_back(s[j]);}
            else after.push_back((1<<n)-1);
            vector<string> gone;
            for(auto x:current)if(find(after.begin(),after.end(),x)==after.end())gone.push_back(labels[x]);
            sort(gone.begin(),gone.end());
            for(auto x:after)if(!labels.count(x))labels[x]=to_string(i)+"("+gone[0]+","+gone[1]+")";
            current=after;
        }
        return labels[(1<<n)-1];
    }
    void cliques() {
        size_t count=chains.size();
        for(int r=0;r<ranks;r++){
            vector<uint32_t> order(count), buffer(count); iota(order.begin(),order.end(),0);
            for(int j=0;j<ranks;j++)if(j!=r){
                vector<uint32_t> sums(states.size()+1);
                for(auto& p:chains)sums[p[j]+1]++;
                partial_sum(sums.begin(),sums.end(),sums.begin());
                for(uint32_t i:order)buffer[sums[chains[i][j]]++]=i;
                order.swap(buffer);
            }
            vector<uint32_t> starts, row(count);
            for(size_t i=0;i<count;i++){
                bool fresh=(i==0);
                if(!fresh){
                    for(int j=0;j<ranks;j++)if(j!=r && chains[order[i]][j]!=chains[order[i-1]][j]){fresh=true;break;}
                }
                if(fresh)starts.push_back(i);
                row[order[i]]=starts.size()-1;
            }
            starts.push_back(count);incidence.push_back(move(row));
            orders.push_back(move(order));boundaries.push_back(move(starts));
        }
    }
    vector<uint8_t> bfs(uint32_t start,bool binary,int radius){
        vector<uint8_t> dist(chains.size(),255);
        vector<vector<uint8_t>> seen;
        for(auto &row:boundaries)seen.emplace_back(row.size());
        vector<uint32_t> queue{start};dist[start]=0;
        for(size_t head=0;head<queue.size();head++){
            auto x=queue[head]; auto d=dist[x];
            if(d>=radius)break;
            for(int r=0;r<ranks;r++){
                auto group=incidence[r][x];
                if(seen[r][group])continue;
                seen[r][group]=1;
                for(auto j=boundaries[r][group];j<boundaries[r][group+1];j++){
                    auto y=orders[r][j];
                    if(dist[y]!=255 || (binary&&!tree[y]))continue;
                    queue.push_back(y);dist[y]=d+1;
                }
            }
        }
        return dist;
    }
public:
    Search(int n_,int cap_) : n(n_),cap(cap_),ranks(n-2){}
    void run(int start_idx,int stop_idx){
        Shape base{};for(int i=0;i<n;i++)base[i]=1<<i;
        Chain p{};generate(state_id(base,n),n,0,p);
        unordered_map<string,uint32_t> repr;
        for(auto x:trees){auto key=shape(x);if(repr.emplace(key,x).second)sources.push_back(x);}
        printf("n=%d cap=%d chains=%zu tree=%zu sources=%zu\n",n,cap,chains.size(),trees.size(),sources.size());fflush(stdout);
        cliques();
        for(int a=start_idx;a<int(sources.size())&&a<stop_idx;a++){
            auto x=sources[a];auto ordinary=bfs(x,true,254);
            int maxd=0;for(auto y:trees)maxd=max(maxd,int(ordinary[y]));
            auto ambient=bfs(x,false,maxd-1);
            for(auto y:trees)if(ambient[y]<ordinary[y]){
                printf("SHORTCUT %u %u: %d < %d\n",x,y,ambient[y],ordinary[y]);
                for(auto idx:{x,y}){for(int r=0;r<ranks;r++){for(auto item:states[chains[idx][r]])if(item)printf("%u,",item);printf(" / ");}puts("");}
                exit(1);
            }
            printf("no shortcut from %d diameter %d\n",a,maxd);fflush(stdout);
        }
    }
};
int main(int argc, char** argv) {
    if (argc < 3 || argc > 5) return 2;
    int n = atoi(argv[1]), cap = atoi(argv[2]);
    int start = argc > 3 ? atoi(argv[3]) : 0;
    int stop = argc > 4 ? atoi(argv[4]) : 999;
    if (n < 2 || n > 7 || cap < 0 || start < 0 || stop <= start) return 2;
    Search s(n, cap);
    s.run(start, stop);
}
