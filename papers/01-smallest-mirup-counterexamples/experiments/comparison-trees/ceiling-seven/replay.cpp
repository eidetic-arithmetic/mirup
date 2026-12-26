#ifdef NDEBUG
#error assertions required
#endif
#include <bits/stdc++.h>
using namespace std;
using I=long long;using V=vector<int>;using B=vector<V>;
struct Proof {
 V data;
 int pos=0;
 int read(){return data.at(pos++);}
 V pattern(int n){
 int len=read();assert(len>=0&&len<=6);V a(len);
 for(auto& i:a){i=read();assert(i>=0&&i<=n);}
 assert(is_sorted(a.begin(),a.end()));return a;
 }
 void end(){assert(pos==data.size());}
};
map<string,Proof> pref,rest;
void load(string file,map<string,Proof>&t){
 ifstream f(file);assert(f);string s;
 while(f>>s){int n;f>>n;assert(f&&n>0&&n<200000000&&!t.count(s));auto &v=t[s].data;v.resize(n);for(int&i:v){f>>i;assert(f);}}
}
I nodes,leaves,prices,packings,splits,cases,missing;
struct State{
 string path; B bins,yes,no;
 void place(int j){
 int n=path.size();path+=char(48+j);
 for(int h=0;h<j;h++)if(bins[h].size()<6){
 V a=bins[h];
 auto same=[&](const V& f){return f.size()==a.size()+1&&equal(a.begin(),a.end(),f.begin());};
 no.erase(remove_if(no.begin(),no.end(),same),no.end());a.push_back(n);no.push_back(a);
 }
 if(j==bins.size())bins.emplace_back();
 bins[j].push_back(n);
 }
 // Variable i is 7 times the size minus one. Combine inequalities before changing to differences.
 void linear(Proof&p,int count,int extra,int dummy=0){
 assert(count>=1&&count<=5000);
 ++leaves;
 int r=path.size(),n=r+max(extra,0);
 vector<I> v(n+1),u(bins.size());I rhs=0,strict=0;
 for(int q=0;q<count;q++){
 int j=p.read();I w=p.read();assert(j>=0&&w>0&&w<=100000000);
 auto sum=[&](const V&a,I z){for(int i:a)v.at(i)+=z;rhs+=z*(7-int(a.size()));};
 if(j<bins.size()){sum(bins[j],w);continue;}
 j-=bins.size();
 if(j<yes.size()){sum(yes[j],w);continue;}
 j-=yes.size();
 if(j<no.size()){sum(no[j],-w);strict+=w;continue;}
 j-=no.size();
 if(j==0){v[n]-=w;strict+=w;continue;}
 if(j==1){v[n]+=w;rhs+=6*w;continue;}
 j-=2;
 if(j<bins.size()){
 if(extra<0){sum(bins[j],w);v[r]+=w;rhs-=w;u[j]-=w;}
 else {sum(bins[j],-w);v[r]-=w;rhs+=w;strict+=w;}
 continue;
 }
 assert(j==bins.size());
 if(extra<0){for(auto& x:u)x+=w;v[r]-=7*w;strict+=w;}
 else {for(auto& x:v)x+=w;rhs+=w*(49-n-1-dummy);if(dummy)strict+=w;}
 }
 assert(rhs<=0&&strict>0);
 I acc=0;for(I x:v){acc+=x;assert(acc>=0);}
 for(I x:u)assert(x>=0);
 }
 void price(Proof&p,int n){
 ++prices;vector<I>w(n+2);I total=0;
 for(int i=0;i<=n;i++){w[i]=p.read();assert(w[i]>=0);}
 for(int i=n;i>=0;i--){w[i]+=w[i+1];total+=w[i];}assert(total>0);
 B forbidden=no;for(V a:bins){a.push_back(path.size());forbidden.push_back(a);}
 // Only test the smallest index in each interval with the same comparison outcomes.
 assert(forbidden.size()<1024);
 auto scan=[&](auto&&self,int lo,int depth,I cost,const int *active,int len)->void{
 assert(7*cost<total);
 if(depth==6)return;
 int live[1024];
 for(int i=lo;i<=n;){
 if(7*(cost+(6-depth)*w[i])<total)break;
 int next=n+1,m=0;bool blocked=false;
 for(int j=0;j<len;j++){
 int a=active[j];auto&g=forbidden[a];
 if(g[depth]<i)continue;
 next=min(next,g[depth]+1);
 if(g.size()==depth+1)blocked=true;
 live[m++]=a;
 }
 if(!blocked)self(self,i,depth+1,cost+w[i],live,m);
 i=next;
 }
 };
 V indices(forbidden.size());iota(indices.begin(),indices.end(),0);
 scan(scan,0,0,0,indices.data(),indices.size());
 }
 void check(Proof&p,int d){
 int n=path.size()+d;int tag=p.read();
 if(tag>0){linear(p,tag,d);return;}
 if(tag==-1){price(p,n);return;}
 if(tag==-2){
 splits++;V a=p.pattern(n);yes.push_back(a);check(p,d);yes.pop_back();
 no.push_back(a);check(p,d);no.pop_back();return;
 }
 assert(tag==-3);++packings;
 V used(n+1);
 for(int i=0;i<8;i++){
 V a=p.pattern(n);for(int j:a)used[j]++;
 no.push_back(a);linear(p,p.read(),d);no.pop_back();
 }
 for(int i:used)assert(i==1);
 }
 void reject(){
 cases++;
 if(!rest.count(path)){missing++;cout<<path<<'\n';return;}
 auto&p=rest.at(path);int tag=p.read();
 if(tag==-1)price(p,path.size());
 else{
 assert(tag==-4);
 int a=p.read();assert(a>0&&a<=42);
 for(int i=0;i<a;i++)check(p,i);
 linear(p,p.read(),0,a);
 }
 p.end();
 }
 void visit(Proof &p){
 if(path.size()==42)return;
 nodes++;
 int tag=p.read();if(tag){linear(p,tag,-1);return;}
 if(bins.size()==8){
 tag=p.read();
 if(tag)linear(p,tag,0);else reject();
 }
 for(int j=0;j<8&&j<=bins.size();j++){
 if(j<bins.size()&&bins[j].size()==6)continue;
 State next=*this;next.place(j);
 if(next.path.size()==12){auto &z=pref.at(next.path);next.visit(z);z.end();}
 else next.visit(p);
 }
 }
};
int main(int argc,char**argv){
 load("prefix.dat",pref);
 for(int i=1;i<argc;i++)load(argv[i],rest);
 State s;s.visit(pref.at("-"));
 for(auto&[_,p]:pref)p.end();
 for(auto&[_,p]:rest)p.end();
 cerr<<"nodes "<<nodes<<" rejections "<<cases<<" missing "<<missing<<" linear "<<leaves<<" price "<<prices<<" packings "<<packings<<" splits "<<splits<<endl;
 if(missing)return 1;cerr<<"VERIFIED"<<endl;
}
