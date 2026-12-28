#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <map>
#include <random>
#include <string>
#include <utility>
#include <vector>
using V=std::vector<double>;
struct Model {
 int n,m; std::vector<std::pair<int,int>> pairs; std::vector<int> idx;
 std::vector<std::vector<std::pair<int,double>>> b,h; V diag;
 Model(int nn):n(nn),m(nn*(nn-1)/2),idx(nn*nn,-1),b(m),h(m),diag(m){
  int a=0; for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){pairs.push_back({i,j});idx[i*n+j]=idx[j*n+i]=a++;}
  std::vector<std::vector<std::pair<int,double>>> bt(m);
  for(a=0;a<m;a++){
   auto [i,j]=pairs[a]; int u=(i+1)%n,v=(j+1)%n; std::map<int,double> row;
   auto add=[&](int p,int q,double x){if(p!=q)row[idx[p*n+q]]+=x;};
   add(i,j,.5);add(u,v,.5);add(i,v,-.5);add(u,j,-.5);
   for(auto [k,x]:row)if(x){b[a].push_back({k,x});bt[k].push_back({a,x});}
  }
  for(a=0;a<m;a++){
   std::map<int,double> row;
   for(auto [k,x]:b[a])for(auto [j,y]:bt[k])row[j]+=x*y;
   for(auto [j,x]:row)if(x){h[a].push_back({j,x});if(j==a)diag[a]=x;}
  }
 }
 V B(const V&x)const{V y(m);for(int i=0;i<m;i++)for(auto[j,v]:b[i])y[i]+=v*x[j];return y;}
 V BT(const V&x)const{V y(m);for(int i=0;i<m;i++)for(auto[j,v]:b[i])y[j]+=v*x[i];return y;}
 V A(const V&x,bool transpose=false)const{
  int nn=n+1; V p(nn*nn);for(int a=0;a<m;a++){auto[i,j]=pairs[a];p[(i+1)*nn+j+1]=x[a];if(transpose)p[(j+1)*nn+i+1]=x[a];}
  for(int i=1;i<=n;i++)for(int j=1;j<=n;j++)p[i*nn+j]+=p[(i-1)*nn+j]+p[i*nn+j-1]-p[(i-1)*nn+j-1];
  auto rect=[&](int i,int j,int k,int l){return p[j*nn+l]-p[i*nn+l]-p[j*nn+k]+p[i*nn+k];};
  V y(m);for(int a=0;a<m;a++){auto[i,j]=pairs[a];y[a]=transpose?rect(i+1,j+1,0,i+1)+rect(i+1,j+1,j+1,n):rect(0,i,i,j)+rect(i,j,j,n);}
  return y;
 }
 double gap(const V&d,const V&w,const V&s)const{
  V x=A(w),y=BT(s);double ans=0;for(int i=0;i<m;i++){double r=x[i]-d[i]-y[i];ans+=.5*r*r+w[i]*s[i];}return ans;
 }
};
double sq(const V&v){double r=0;for(double x:v)r+=x*x;return r;}
struct Result{int steps;double seconds,gap,loss;};
Result dual(const Model&M,const V&d,double tol,int cap){
 V b=M.B(d),s(M.m),w=b,feas(M.m);double gap=1e300; int t=0;
 auto start=std::chrono::steady_clock::now();
 for(t=0;t<cap;t++){
  for(int i=0;i<M.m;i++){double v=std::max(0.,s[i]-w[i]/M.diag[i]),delta=v-s[i];s[i]=v;if(delta)for(auto[j,x]:M.h[i])w[j]+=delta*x;}
  if(t%10==0||t==cap-1){for(int i=0;i<M.m;i++)feas[i]=std::max(0.,w[i]);gap=M.gap(d,feas,s);if(gap<=tol)break;}
 }
 V r=M.A(feas);for(int i=0;i<M.m;i++)r[i]-=d[i];
 return {std::min(t+1,cap),std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count(),gap,.5*sq(r)};
}
Result dualLocal(const Model&M,const V&d,double tol,int cap){
 V z=d,s(M.m),feas(M.m);double gap=1e300; int t=0;
 auto start=std::chrono::steady_clock::now();
 for(t=0;t<cap;t++){
  for(int i=0;i<M.m;i++){double g=0;for(auto[j,x]:M.b[i])g+=x*z[j];double v=std::max(0.,s[i]-g/M.diag[i]),delta=v-s[i];s[i]=v;if(delta)for(auto[j,x]:M.b[i])z[j]+=delta*x;}
  if(t%10==0||t==cap-1){feas=M.B(z);for(double&x:feas)x=std::max(0.,x);gap=M.gap(d,feas,s);if(gap<=tol)break;}
 }
 V r=M.A(feas);for(int i=0;i<M.m;i++)r[i]-=d[i];
 return {std::min(t+1,cap),std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count(),gap,.5*sq(r)};
}
Result primal(const Model&M,const V&d,double tol,int cap){
 V x=M.B(d);for(double&v:x)v=std::max(0.,v);V y=x; double a=1,alpha=1-std::cos(std::acos(-1.)/M.n),step=alpha*alpha,gap=1e300;int t;
 auto start=std::chrono::steady_clock::now();
 for(t=0;t<cap;t++){
  V r=M.A(y);for(int i=0;i<M.m;i++)r[i]-=d[i];V g=M.A(r,true),next(M.m);double restart=0;
  for(int i=0;i<M.m;i++){next[i]=std::max(0.,y[i]-step*g[i]);restart+=g[i]*(next[i]-x[i]);}
  double anew=(1+std::sqrt(1+4*a*a))/2, momentum=(a-1)/anew;
  if(restart>0){anew=1;momentum=0;}
  for(int i=0;i<M.m;i++)y[i]=next[i]+momentum*(next[i]-x[i]);x.swap(next);a=anew;
  if(t%10==0||t==cap-1){r=M.A(x);for(int i=0;i<M.m;i++)r[i]-=d[i];V s=M.A(r,true);for(double&v:s)v=std::max(0.,v);gap=M.gap(d,x,s);if(gap<=tol)break;}
 }
 V r=M.A(x);for(int i=0;i<M.m;i++)r[i]-=d[i];
 return {std::min(t+1,cap),std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count(),gap,.5*sq(r)};
}
int main(int argc,char**argv){
 int n=argc>1?std::stoi(argv[1]):32, seed=argc>2?std::stoi(argv[2]):1, cap=argc>3?std::stoi(argv[3]):20000; Model M(n);std::mt19937 rng(seed);std::normal_distribution<double>gauss;std::uniform_real_distribution<double>unif;
 for(int kind=0;kind<3;kind++){
  V w(M.m);for(int i=0;i<M.m;i++){auto[a,b]=M.pairs[i];if(kind==0)w[i]=(b==a+1||a==0&&b==n-1)?1:0;else if(kind==1)w[i]=(unif(rng)<4./n)?unif(rng):0;else w[i]=unif(rng);}
  V d=M.A(w);double scale=std::sqrt(sq(d)/M.m);for(double&v:d)v=std::max(0.,v+.05*scale*gauss(rng));double tol=1e-8*sq(d);
  for(int method=0;method<3;method++){Result r=method==2?primal(M,d,tol,cap):method==1?dual(M,d,tol,cap):dualLocal(M,d,tol,cap);std::cout<<std::setprecision(10)<<n<<","<<seed<<","<<kind<<","<<(method==2?"primal_apgd":method==1?"dual_cd":"dual_local")<<","<<r.steps<<","<<r.seconds<<","<<r.gap/tol<<","<<r.loss<<"\n"<<std::flush;}
 }
}
