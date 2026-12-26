#include<bits/stdc++.h>
using namespace std;
int solve(int m,int n,double *T,double *out) {
 vector<int> idx(m+n);
 iota(idx.begin(),idx.end(),0);
 int k=n+1;double *c=T+m*k;
 for(int it=0;it<1000;it++){
  int s=-1;
  for(int j=0;j<n;j++)if(c[j]<-1e-8&&(s<0||(it>=90?idx[j]<idx[s]:c[j]<c[s]-1e-8)))s=j;
  if(s<0){
   for(int i=0;i<m;i++)if(idx[n+i]<n)out[idx[n+i]]=T[i*k+n];
   for(int j=0;j<n;j++)if(idx[j]>=n)out[idx[j]]=c[j];
   return 1;
  }
  int b=-1;double u=1e60;
  for(int i=0;i<m;i++)if(T[k*i+s]>1e-8){
   double a=T[k*i+n]/T[k*i+s];
   if(a<u-1e-9 || (abs(a-u)<1e-9 && idx[n+i]<idx[n+b])){b=i;u=a;}
  }
  assert(b>=0);
  swap(idx[s],idx[n+b]);
  double *p=T+b*k;double inv=1/p[s];p[s]=1;
  for(int j=0;j<k;j++)p[j]*=inv;
  for(int i=0;i<=m;i++)if(i!=b){double *q=T+i*k;double z=q[s];q[s]=0;
   for(int j=0;j<k;j++)q[j]-=z*p[j];}
 }return 0;
}
constexpr int Q=15,L=8;
using A=array<int,Q>;
bool le(A x,A y){for(int i=0;i<Q;i++)if(x[i]>y[i])return false;return true;}
A cap(A a){
 int v=L;for(int i=Q-1;i>=0;i--)a[i]=v=min<int>(v,a[i]);return a;}
A rem(A a={},A b={}){
 A v{};for(int i=0;i<Q;i++)v[i]=i+1-a[i]-b[i];return v;}
struct Dom{
 A hi;vector<A> lo;
 void cut(A v){
 if(v[0]<0)return;
 vector<A> fresh;
 int n=0;
 for(A a:lo){
 if(!le(a,v)){lo[n++]=a;continue;}
 for(int i=0;i<Q;i++)if((i==Q-1||v[i]<v[i+1])&&v[i]<hi[i]){
 A b=a;
 for(int k=i;k<Q&&b[k]<=v[i];k++)b[k]=v[i]+1;
 fresh.push_back(b);}
 }
 lo.resize(n);
 for(auto&b:fresh){
 bool add=1;for(auto&a:lo)if(le(a,b)){add=0;break;}
 if(!add)continue;
 int k=n;for(int i=n;i<lo.size();i++)if(!le(b,lo[i]))lo[k++]=lo[i];
 lo.resize(k);lo.push_back(b);
 }
 }
 void bound(A a){
 for(int i=0;i<Q;i++)hi[i]=min(hi[i],a[i]);
 erase_if(lo,[&](A b){return !le(b,hi);});}
};
struct P{A a;int j;double x;};
int calls;
void go(vector<Dom>d){
 int m=d.size(),n=m-1;
 if(++calls%50000==0)cerr<<calls<<endl;
 for(int j=1;j<m;j++){
 A w=cap(rem(d[j].hi));
 for(int i=0;i<m;i++)if(i!=j)d[i].cut(w);}
 for(int i=1;i<m;i++)if(d[i].lo.empty()){cout<<"X\n";return;}
 vector<P> act;
 if(d[0].lo.size()&&d[0].lo[0][Q-1]==0)act.push_back({{},0,13});
 else{
 int N=0;for(int j=0;j<m;j++)N+=d[j].lo.size();
 int R=Q+n,W=N+1;vector<double> v((R+1)*W),x(R+N);
 for(int i=0;i<R;i++)v[i*W+N]=i<Q?i+1:1;
 int h=0;
 for(int j=0;j<m;j++)for(auto a:d[j].lo){
 for(int i=0;i<Q;i++)v[i*W+h]=a[i];
 if(j)v[(Q+j-1)*W+h]=1;v[R*W+h++]=-1;}
 assert(solve(R,N,v.data(),x.data()));
 if(v.back()<3-1e-7){
 cout<<"L";for(int i=0;i<Q;i++)cout<<" "<<max(0LL,llround(x[N+i]*1e8));cout<<"\n";return;}
 h=0;for(int j=0;j<m;j++)for(auto a:d[j].lo){if(x[h]>1e-7)act.push_back({a,j,x[h]});h++;}
 }
 for(int j=1;j<m;j++)if(none_of(act.begin(),act.end(),[&](P a){return a.j==j;}))act.push_back({d[j].lo[0],j,0});
 stable_sort(act.begin(),act.end(),[](auto&a,auto&b){return a.x>b.x;});
 double best=-1e9;P choice[2];A slack;
 for(auto&a:act)for(auto&b:act){
 if(a.j&&a.j==b.j)continue;
 A w=rem(a.a,b.a); if(*min_element(w.begin(),w.end())>=0){
 double val=a.x+b.x;
 if(val>best){best=val;choice[0]=a;choice[1]=b;slack=w;}}}
 assert(best>=0);
 int free=0,pos=-1;
 for(int i=0;i<2;i++){
 auto [a,j,z]=choice[i];
 if(!j){free++;continue;}
 A w=slack;for(int h=0;h<Q;h++)w[h]+=a[h]-d[j].hi[h];
 if(*min_element(w.begin(),w.begin()+Q)<0){pos=i;break;}slack=w;
 }
 int j=0;A u;
 if(pos>=0){
 auto p=choice[pos];j=p.j;u=p.a;for(int h=0;h<Q;h++)u[h]+=slack[h];u=cap(u);
 }else{
 assert(free);
 double old=-1e10;
 for(int i=0;i<2;i++)if(!choice[i].j){
 A a=choice[i].a;for(int h=0;h<Q;h++)a[h]+=slack[h]/free;a=cap(a);
 double sc=0;for(int h=0;h<Q;h++)sc+=a[h]*1./(1+h);
 if(sc>old){u=a;old=sc;}}
 }
 cout<<j<<" ";for(int h=0;h<Q;h++)cout<<int(u[h]);cout<<"\n";
 auto e=d;
 if(j)e[j].bound(u);else{e.push_back(e[0]);e.back().bound(u);}
 d[j].cut(u);
 go(move(e));go(move(d));
}
int main(){A a{};a.fill(L);go({{a,{A{}}}});cerr<<calls<<endl;}
