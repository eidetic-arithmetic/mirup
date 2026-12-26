#include "core.h"
using A=array<int,L>;
bool dom(const A&v,const A&u){for(int i=0;i<L;i++)if(v[i]>u[i])return false;return true;}
vector<A> patterns(const State &s,int tail){
 int n=s.n+tail;vector<A> w(1),tmp; B g=s.G;
 for(auto a:s.b)if(a.size()<L){a.push_back(s.n);g.push_back(a);}
 reverse(g.begin(),g.end());
 for(auto &f:g){
 if(f.size()>L)continue;
 tmp.clear();
 for(auto &v:w){
 bool ok=false;for(int i=0;i<f.size();i++)if(v[i]>f[i]){ok=true;break;}
 if(ok){tmp.push_back(v);continue;}
 for(int i=0;i<f.size();i++){
 A z=v;for(int j=i;j<L;j++)z[j]=max(z[j],f[i]+1);tmp.push_back(z);}
 }
 if(tmp.size()==w.size()){w.swap(tmp);continue;}
 sort(tmp.begin(),tmp.end());w.clear();
 for(auto &v:tmp){
 bool ok=true;for(auto &u:w)if(dom(u,v)){ok=false;break;}
 if(ok)w.push_back(v);
 }
 }
 return w;
}
bool price(const State&s,int tail,B* active=nullptr){
 int n=s.n+tail;
 auto w=patterns(s,tail);
 int m=w.size(),W=n+2;
 vector<double> T((m+1)*W),x(m+W);
 for(int i=0;i<m;i++){
 auto p=T.data()+W*i;
 for(int j:w[i])if(j<=n)p[j]++;
 for(int j=1;j<=n;j++)p[j]+=p[j-1];p[n+1]=1;
 }
 for(int i=0;i<=n;i++)T[m*W+i]=-i-1;
 if(!solve(m,n+1,T.data(),x.data()))throw runtime_error("dual");
 if(T.back()>K+1e-7){
 cert.push_back(-1);
 for(int i=0;i<=n;i++)cert.push_back(max(0,int(round(x[i]*1e9))));
 return true;}
 if(active){
 vector<pair<double,int>> u;
 for(int j=0;j<m;j++)if(x[n+1+j]>1e-7)u.emplace_back(-x[n+1+j],j);
 sort(u.begin(),u.end());
 for(auto [val,j]:u){
 V a;for(auto i:w[j])if(i<=n)a.push_back(i);active->push_back(a);}
 }
 return false;
}
using VD=vector<double>;
thread_local int steps,limit=50,mode=0;
bool branch(State&s,int tail,int depth=0);
bool split(State&s,int tail,int depth,V a,bool yes=true){
 cert.push_back(-2);cert.push_back(a.size());for(int i:a)cert.push_back(i);
 s.F.push_back(a);bool ok1=yes?branch(s,tail,depth+1):!fits(s,tail,0,nullptr,true);s.F.pop_back();if(!ok1)return false;
 s.G.push_back(a);bool ok=branch(s,tail,depth+1);s.G.pop_back();return ok;
}
bool branch(State&s,int tail,int depth){
 if(steps%5000==4999)cerr<<s.path<<" step "<<steps<<" tail "<<tail<<" depth "<<depth<<endl;
 if(++steps>limit||depth>500)return false;
 VD v;
 if(!fits(s,tail,0,&v,true))return true;
 B act;
 if(price(s,tail,&act))return true;
 int n=s.n+tail;
 auto ask=[&](){
 // Look for a rounded price cut at the current numerical point.
 for(int d=2;d<=33;d++){
 V val(n+1);int tot=0;
 for(int i=0;i<=n;i++)tot+=val[i]=int(floor(v[i]*d/7-1e-7));
 if(tot<=7*(d-1))continue;
 V best;double quality=-1;
 for(auto a:act){
 int z=0;for(int i:a)z+=val[i];if(z<d)continue;
 while(z-val[a.back()]>=d){z-=val[a.back()];a.pop_back();}
 for(int i=int(a.size())-1;i>=0;i--){
 int j=a[i];while(j<n&&z-val[a[i]]+val[j+1]>=d)j++;
 z+=val[j]-val[a[i]];a[i]=j;
 }
 sort(a.begin(),a.end());
 double wt=0;for(int i:a)wt+=v[i];
 if(wt>quality){quality=wt;best=a;}
 }
 if(!best.empty())return split(s,tail,depth,best);
 }
 sort(act.begin(),act.end(),[&](auto&a,auto&b){auto cost=[&](auto&c){double t=0;for(int i:c)t+=v[i];return t;};return cost(a)>cost(b);});
 for(auto &a:act){
 if(a.empty())continue;
 s.F.push_back(a);bool ok=fits(s,tail);s.F.pop_back();
 if(!ok){
 while(a.size()>1){auto t=a;t.pop_back();s.F.push_back(t);bool f=fits(s,tail);s.F.pop_back();if(f)break;a=t;}
 for(int i=a.size()-1;i>=0;i--){
 int lo=a[i],hi=1+(i+1==a.size()?n:a[i+1]);
 while(lo+1<hi){int mid=(lo+hi)/2;a[i]=mid;
 s.F.push_back(a);bool f=fits(s,tail);s.F.pop_back();if(f)hi=mid;else lo=mid;}
 a[i]=lo;}
 return split(s,tail,depth,a,false);
 }}
 for(auto a:act){
 double wt=0;for(int i:a)wt+=v[i];if(wt<=K+1e-7)continue;
 while(wt-v[a.back()]>K+1e-7){wt-=v[a.back()];a.pop_back();}
 for(int i=int(a.size())-1;i>=0;i--){
 int u=a[i],hi=i==int(a.size())-1?n:a[i+1];
 while(u<hi&&wt-v[a[i]]+v[u+1]>K+1e-7)u++;
 wt+=v[u]-v[a[i]];a[i]=u;
 }
 return split(s,tail,depth,a);
 }
 for(auto &a:act)if(!a.empty()&&find(s.F.begin(),s.F.end(),a)==s.F.end())return split(s,tail,depth,a);
 return false;};
 mt19937 rng(mode+43);
 V seq(n+1);iota(seq.begin(),seq.end(),0);
 B best;double score=100.;
 for(int it=0;it<12;it++){
 B b(H);VD load(H);
 if(it){VD p=v;for(auto&x:p)x*=1+0.65*rng()/rng.max();sort(seq.begin(),seq.end(),[&](int i,int j){return p[i]>p[j];});}
 for(int i:seq){int j=min_element(load.begin(),load.end())-load.begin();load[j]+=v[i];b[j].push_back(i);}
 for(int z=0;z<16;z++){
 int j=max_element(load.begin(),load.end())-load.begin();
 double gain=1e-7;int aa=-1,bb=-1,hh=-1;
 for(int h=0;h<H;h++)if(h!=j)for(int i:b[j])for(int r=-1;r<int(b[h].size());r++){
 int q=r==-1?-1:b[h][r];double d=v[i]-(q==-1?0:v[q]);double g=min(d,load[j]-load[h]-d);
 if(g>gain){gain=g;aa=i;bb=q;hh=h;}}
 if(hh<0)break;
 auto move=[&](int i,int j,int h){b[j].erase(find(b[j].begin(),b[j].end(),i));load[j]-=v[i];b[h].push_back(i);load[h]+=v[i];};
 move(aa,j,hh);if(bb>=0)move(bb,hh,j);
 }
 double mx=*max_element(load.begin(),load.end());
 if(mx<score){score=mx;best=b;}if(score<6.6)break;
 }
 if(score>K+1e-7){
 B b(H);VD l(H);int tries=0;
 auto rec=[&](auto&& self,int i)->bool{
 if(i>n)return true;
 if(++tries>30000)return false;
 int j=H;
 for(int h=0;h<H;h++)if(l[h]+v[i]<=K+1e-7){j=h;break;}
 if(j==H)return false;
 for(int h=j;h<H;h++)if(l[h]+v[i]<=K+1e-7){
 bool same=false;for(int r=j;r<h;r++)if(abs(l[r]-l[h])<1e-7)same=true;
 if(same)continue;
 l[h]+=v[i];b[h].push_back(i);if(self(self,i+1))return true;
 l[h]-=v[i];b[h].pop_back();
 if(l[h]<1e-7)break;
 }return false;
 };
 if(!rec(rec,0))return ask();best=b;
 }
 V q;double high=-1;
 for(auto &a:best){
 sort(a.begin(),a.end());double wt=0;for(int i:a)wt+=v[i];
 if(wt<=high)continue;
 s.G.push_back(a);bool possible=fits(s,tail);s.G.pop_back();
 if(possible){high=wt;q=a;}
 }
 if(q.empty()){
 cert.push_back(-3);
 for(auto &a:best){cert.push_back(a.size());for(int i:a)cert.push_back(i);
 s.G.push_back(a);if(fits(s,tail,0,nullptr,true))throw runtime_error("bad");s.G.pop_back();}
 return true;
 }
 return split(s,tail,depth,q);
}
bool run(string path){
 State s;for(char c:path)s.put(c-48);
 steps=0;
 if(price(s,0))return true;
 int start=cert.size();cert.push_back(-4);cert.push_back(0);
 for(int a=0;a<=42;a++){
 cert[start+1]=a;
 if(a&&!fits(s,0,a,nullptr,true))return true;
 if(!branch(s,a))return false;
 }
 return false;
}
int main(int argc,char**argv){
 ofstream out(argv[3]);vector<string> paths;string p;
 while(cin>>p)paths.push_back(p);
 atomic<long> done,failed,total;done=failed=total=0;
#pragma omp parallel for schedule(dynamic)
 for(int i=0;i<paths.size();i++){
 auto p=paths[i];limit=atoi(argv[1]);mode=atoi(argv[2]);bool ok=false;
 cert.clear();try{ok=run(p);}catch(exception& e){cerr<<e.what()<<" "<<p<<endl;}
 if(ok){
#pragma omp critical
 {out<<p<<" "<<cert.size();for(int i:cert)out<<" "<<i;out<<"\n";}
 }
 total+=steps;
 if(!ok){
 failed++;
#pragma omp critical
 cout<<p<<"\n";
 }
 if(++done%1==0)cerr<<done<<" "<<total<<" "<<failed<<" "<<clock()/1e6<<endl;
 }
 cerr<<done<<" "<<total<<" "<<failed<<" "<<clock()/1e6<<endl;
}
