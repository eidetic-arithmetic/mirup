// Replay integer certificates for LP ceilings 5 and 6. Standard C++17.
#ifdef NDEBUG
#error Build with assertions enabled
#endif
#include <cassert>
#include <iostream>
#include <fstream>
#include <string>
#include <vector>
#include <algorithm>
using namespace std;
using V=vector<int>;
using B=vector<V>;
using Z=long long;
int k,h,L;
long nodes=0,inequalities=0,weights=0,packings=0;
struct N{int value=-1;vector<N> a;};
string raw;
size_t at=0;
N readnode(){
 N t;
 if(raw.at(at)=='['){
  at++;
  if(raw.at(at)!=']')while(true){
   t.a.push_back(readnode());
   if(raw.at(at)!=',')break;
   at++;
  }
  assert(raw.at(at++)==']');
 }else{
  assert(isdigit(raw.at(at)));
  t.value=0;
  while(isdigit(raw.at(at))){
   assert(t.value<10000000);
   t.value=t.value*10+raw.at(at++)-'0';
  }
 }
 return t;
}
int number(const N& t){assert(t.value>=0);return t.value;}
int tag(const N& t){return number(t.a.at(0));}
V listof(const N& t){
 assert(t.value==-1);
 V v; for(auto& a:t.a)v.push_back(number(a));
 return v;
}
void linear(const N& t,int n,int rejected,const B& bins,const B& yes,const B& no,bool final,int tail){
 assert(tag(t)==0 && t.a.size()%2==1);
 inequalities++;
 int m=n+1+(int)yes.size()+no.size()+bins.size()+h+1+(final?h:0);
 vector<Z> w(m),sum(n+1+h);
 for(size_t i=1;i<t.a.size();i+=2)w.at(number(t.a[i]))+=number(t.a[i+1]);
 // Work in capacity k. The load and size variables are also multiplied by k.
 int j=0;Z rhs=0,strict=0;
 for(int a=1;a<=n;a++){sum[a]+=w[j];sum[a-1]-=w[j++];}
 for(auto& f:yes){
  for(int i:f)sum.at(i)+=w[j];
  rhs+=k*w[j++];
 }
 for(auto& g:no){
  for(int i:g)sum.at(i)-=w[j];
  rhs-=k*w[j];strict+=w[j++];
 }
 sum[n]-=k*w[j];rhs-=k*w[j];strict+=w[j++];
 for(int a=0;a<h;a++){
  int load=n+1+a;
  if(a<(int)bins.size()){
   for(int i:bins[a])sum[i]+=w[j];
   sum[load]-=w[j++];
  }
  sum[load]-=w[j];sum[rejected]-=w[j];rhs-=k*w[j];strict+=w[j++];
 }
 for(int i=rejected;i<=n+h;i++)sum[i]+=w[j];
 if(tail)strict+=w[j];
 rhs+=(k*k-tail)*w[j++];
 if(final){
  assert(bins.size()==size_t(h));
  for(auto& f:bins){
   for(int i:f)sum[i]-=w[j];
   sum[rejected]-=w[j];rhs-=k*w[j];strict+=w[j++];
  }
 }
 assert(j==m && *min_element(sum.begin(),sum.end())>=0);
 assert(rhs<0 || (rhs==0&&strict>0));
}
void price(const N& t,int n,const B& no){
 weights++;
 V a=listof(t);assert(a.size()==size_t(n+2));
 vector<Z> p(n+2);
 Z total=0;
 for(int i=n;i>=0;i--){p[i]=p[i+1]+a[i+1];total+=p[i];}
 assert(total>0);
 // Enumerate nondescending multisets. Whenever the threshold is
 // reached there must be a forbidden comparison dominated by it.
 V pat;
 auto rec=[&](auto&& self,int start,Z charge)->void{
  if(k*charge>=total){
   for(auto& f:no){
    if(f.size()>pat.size())continue;
    bool bad=true;
    for(int j=0;j<(int)f.size();j++)if(f[j]<pat[j]){bad=false;break;}
    if(bad)return;
   }
   assert(false);
  }
  for(int i=start;i<=n;i++){
   if(k*(charge+(L-int(pat.size()))*p[i])<total)break;
   pat.push_back(i);self(self,i,charge+p[i]);pat.pop_back();
  }
 };
 rec(rec,0,0);
}
void terminal(const N& t,int n,int bad,const B& bins,B yes,B no,int tail,bool known=false){
 int z=tag(t);assert(n>=bad && n<100 && tail<100);
 if(z==0)return linear(t,n,bad,bins,yes,no,true,tail);
 if(z==1)return price(t,n,no);
 if(z==2){
  assert(t.a.size()==4);
  V p=listof(t.a[1]);assert(!p.empty() && p.size()<=size_t(L) && is_sorted(p.begin(),p.end()) && p.back()<=n);
  yes.push_back(p);terminal(t.a[2],n,bad,bins,yes,no,tail,known);yes.pop_back();
  no.push_back(p);terminal(t.a[3],n,bad,bins,yes,no,tail,known);return;
 }
 assert(known && z==4 && t.a.size()==3 && t.a[1].a.size()==size_t(h)&&t.a[2].a.size()==size_t(h));
 V remaining(n+1,1);remaining[n]+=tail;
 for(int a=0;a<h;a++){
  V p=listof(t.a[1].a[a]);
  for(int i:p)remaining.at(i)--;
  no.push_back(p);linear(t.a[2].a[a],n,bad,bins,yes,no,true,tail);no.pop_back();
 }
 for(int i:remaining)assert(i==0);
 packings++;
}
void prefix(const N& t,int n,B bins,B yes,B no){
 nodes++;
 if(n==k*L){assert(t.value==-1 && t.a.empty());return;}
 if(tag(t)==0)return linear(t,n,n,bins,yes,no,false,0);
 assert(tag(t)==3);
 size_t child=1;
 if(bins.size()==size_t(h)){
  auto& branch=t.a.at(child++);
  int z=tag(branch);
  if(z==0)linear(branch,n,n,bins,yes,no,true,0);
  else{
   B extra=no;
   for(auto a:bins)if(int(a.size())<L){a.push_back(n);extra.push_back(a);}
   if(z==5||z==6){
    int top=branch.a.size()-2;
    assert(top>=0 && top<100);
    for(int i=0;i<top;i++)
     terminal(branch.a[i+1],n+(z==6?i:0),n,bins,yes,extra,z==5?i:0,true);
    linear(branch.a.back(),n,n,bins,yes,extra,true,top);
   }else terminal(branch,n,n,bins,yes,extra,0);
  }
 }

 for(auto& bin:bins){
  if(int(bin.size())==L)continue;
  bin.push_back(n);yes.push_back(bin);
  prefix(t.a.at(child++),n+1,bins,yes,no);
  no.push_back(bin);yes.pop_back();bin.pop_back();
 }
 if(int(bins.size())<h){bins.push_back({n});yes.push_back({n});prefix(t.a.at(child++),n+1,bins,yes,no);}
 assert(child==t.a.size());
}
int main(int argc,char**argv){
 assert(argc==3);k=stoi(argv[1]);assert(2<=k&&k<=6);L=k-1;h=k+1;
 ifstream f(argv[2]);assert(f);f>>raw;
 assert(raw.size()<25000000);
 auto t=readnode();assert(at==raw.size());prefix(t,0,{},{},{});
 cout<<"OK "<<k<<"  prefixes "<<nodes<<"  linear "<<inequalities<<"  prices "<<weights<<"  packings "<<packings<<endl;
}
