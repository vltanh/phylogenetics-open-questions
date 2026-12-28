#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using W=unsigned __int128;
struct Hash { size_t operator()(W x) const {return uint64_t(x)^(uint64_t(x>>64)*11400714819323198485ull);} };
struct Entry {W d,a,b;};
int pop(W x) {return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
string dec(W x) {
    if (x==0) return "0";
    string s;
    while (x) {s.push_back(char('0'+x%10));x/=10;}
    reverse(s.begin(),s.end());
    return s;
}
int main(int argc,char**argv) {
    if (argc < 4) {
        cerr << "Usage: certify ORDER HOST_BUDGET TARGET_RANK..." << endl;
        return 2;
    }
    int order=stoi(argv[1]),cap=stoi(argv[2]),cutoff=cap/2;
    if (order < 1 || cap < 2) {
        cerr << "The target order must be positive and the host budget at least two." << endl;
        return 2;
    }
    vector<vector<int>> layers(order+1);
    vector<pair<int,int>> shapes{{0,0}};
    layers[1]={0};
    for(int n=2;n<=order;n++) for(int a=1;2*a<=n;a++)
      for(int u:layers[a])for(int v:layers[n-a])if(a!=n-a||u<=v) {
        layers[n].push_back(shapes.size()); shapes.emplace_back(u,v);
      }
    vector<int> targets;
    for (int i=3;i<argc;i++) {
        int k=stoi(argv[i]);
        if (k < 0 || k >= int(shapes.size()) ||
            !binary_search(layers[order].begin(),layers[order].end(),k)) {
            cerr << "Each target must be a shape of the stated order." << endl;
            return 2;
        }
        targets.push_back(k);
    }
    set<int> closure{0};
    auto add=[&](auto&&f,int k)->void {if(closure.insert(k).second) {f(f,shapes[k].first);f(f,shapes[k].second);}};
    for(auto k:targets)add(add,k);
    if (closure.size() >= 128) {
        cerr << "The numerical verifier supports at most 127 closure patterns." << endl;
        return 2;
    }
    vector<int> indices(closure.begin(),closure.end()), rank(shapes.size());
    for(int i=0;i<int(indices.size());i++) rank[indices[i]]=i;
    vector<pair<int,int>> rules;
    for(auto i:indices)rules.emplace_back(rank[shapes[i].first],rank[shapes[i].second]);
    W required=0;
    for(int t:targets)required|=W(1)<<rank[t];
    auto make=[&](W d) {
        Entry m{d,0,0};
        for(int i=1;i<int(rules.size());i++) {
            auto [a,b]=rules[i];
            if(d>>a&1)m.a|=W(1)<<i;
            if(d>>b&1)m.b|=W(1)<<i;
        }
        return m;
    };
    vector<vector<Entry>> fronts(cap+1);
    fronts[1]={make(1)};
    for(int n=2;n<=cap;n++) {
        unordered_set<W,Hash> candidates;
        for(int a=1;2*a<=n;a++) for(auto x:fronts[a])for(auto y:fronts[n-a])
          candidates.insert(x.d|y.d|(x.a&y.b)|(x.b&y.a));
        vector<W> sorted(candidates.begin(),candidates.end());
        sort(sorted.begin(),sorted.end(),[](W x,W y) {return pair{pop(x),x}>pair{pop(y),y};});
        for(W k:sorted)if(none_of(fronts[n].begin(),fronts[n].end(),[&](auto p){return (k&~p.d)==0;}))
          fronts[n].push_back(make(k));
        cerr<<n<<" "<<fronts[n].size()<<endl;
    }
    auto possible=[&](int n,W mask) {
        return any_of(fronts[n].begin(),fronts[n].end(),[&](auto p){return (mask&~p.d)==0;});
    };
    auto forced=[&](W want,Entry p) {
        vector<W> terms{0};
        for(int i=1;i<int(rules.size());i++)if((want>>i&1)&&!(p.d>>i&1)) {
            auto [l,r]=rules[i];
            bool a=p.a>>i&1,b=p.b>>i&1;
            if(a&&b&&l!=r) {
                unsigned count=terms.size();
                for(unsigned t=0;t<count;t++) {
                    terms.push_back(terms[t]|(W(1)<<l));
                    terms[t]|=W(1)<<r;
                }
            } else {
                for(W &t:terms)t|=W(1)<<(a?r:b?l:i);
            }
        }
        return terms;
    };
    vector<set<W>> bad(cap+1);
    vector<pair<int,W>> work;
    auto viable_as_proof=[&](int n,W want) {
        if(n<=cutoff)return !possible(n,want);
        for(int a=1;2*a<=n;a++)for(auto x:fronts[a]) {
            for(W t:forced(want,x))if(possible(n-a,t))return false;
        }
        return true;
    };
    auto adjoin=[&](int n,W mask) {
        for(auto b:bad[n])if((b&~mask)==0)return;
        if(!viable_as_proof(n,mask)) {
            cerr<<"FORCED NOT ENOUGH "<<n<<" "<<dec(mask)<<" actual possible "<<possible(n,mask)<<endl;
            exit(1);
        }
        // Minimize the set while retaining its check by forced singleton demands.
        // A rejected larger subtree must itself obey this property too.
        for(int i=0;i<int(rules.size());i++)if (mask>>i&1) {
            W trial=mask^(W(1)<<i);
            if(viable_as_proof(n,trial))mask=trial;
        }
        if(bad[n].insert(mask).second)work.emplace_back(n,mask);
    };
    adjoin(cap,required);
    for(size_t i=0;i<work.size();i++) {
        auto [n,mask]=work[i];
        if(n<=cutoff)continue;
        for(int a=1;2*a<=n;a++)for(auto x:fronts[a])for(W t:forced(mask,x))adjoin(n-a,t);
    }
    cout<<order<<" "<<cap<<" "<<cutoff<<" "<<indices.size()<<" "<<dec(required)<<"\n";
    for(int k=0;k<int(indices.size());k++)cout<<indices[k]<<" "<<rules[k].first<<" "<<rules[k].second<<"\n";
    for(int n=1;n<=cutoff;n++){
        cout<<"front "<<n<<" "<<fronts[n].size()<<"\n";
        for(auto e:fronts[n])cout<<dec(e.d)<<" "<<dec(e.a)<<" "<<dec(e.b)<<"\n";
    }
    for(int n=1;n<=cap;n++) if(!bad[n].empty()) {
        cout<<"negative "<<n<<" "<<bad[n].size()<<"\n";
        for(auto b:bad[n])cout<<dec(b)<<"\n";
        cerr<<"negative "<<n<<" "<<bad[n].size()<<endl;
    }
}
