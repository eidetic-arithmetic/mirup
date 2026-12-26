#include<bits/stdc++.h>
using namespace std;
const int C=2000000;
using V=vector<int>;using U=uint64_t;
struct G{int k;V u,v,w,cycles;
 V weights(){
 V r(2*k,C),z=w;
 for(int i=0;i<w.size();i++){assert(u[i]!=v[i]);r[u[i]]-=w[i];r[v[i]]-=w[i];}
 int h=0;
 for(int l:cycles){int s=0;for(int i=0;i<l;i++)s+=i%2?-r[h+i]:r[h+i];int a=s/2;
 for(int i=0;i<l;i++){a=r[h+i]-a;z.push_back(a);}assert(a==s/2&&2*a==s);h+=l;}
 sort(z.rbegin(),z.rend());
 if(z.back()*k<=C||adjacent_find(z.begin(),z.end())!=z.end())z.clear();return z;
 }
};
int bin(const V&w,int k,int alg){
 V b(k+1);int peak=0;
 for(int i:w){
 int j=-1;
 for(int h=0;h<=k;h++)if(b[h]+i<=C&&(j<0||(alg==1&&b[h]>b[j])||(alg==2&&b[h]<b[j])))j=h;
 if(j<0)return i+*min_element(b.begin(),b.end())-C;
 b[j]+=i;peak=max(peak,b[j]);
 }
 return peak-C;
}
int repair(const V&w,int k){
 for(int m=0;m<100;m++){
 V a=w;mt19937 rnd(m+20);if(m<50)swap(a[m%a.size()],a.back());else shuffle(a.begin(),a.end(),rnd);
 if(bin(a,k,1)<=0)return m;
 }return 100;
}
int k,n;V w;vector<vector<U>> full;
void gen(int l,int b,U a){
 if(!b){for(U z=a;z;z&=z-1)full[__builtin_ctzll(z)].push_back(a);return;}
 for(int i=l;i<n;i++){
 if(w[i]*(k-1-__builtin_popcountll(a))<b)return;
 if(w[i]<=b)gen(i+1,b-w[i],a|(1ULL<<i));
 }
}
bool exact(U a){
 if(!a)return true;
 int j=__builtin_ctzll(a);
 for(U p:full[j])if((a&p)==p&&exact(a^p))return true;
 return false;
}
void run(int seed){
 mt19937 rng(seed);auto rnd=[&](int i){return int(rng()%i);};
 long valid=0;V counts(4);set<V> seen;
 for(int R=0;R<180;R++){
 G g;g.k=k;g.cycles={3,2*k-3};if(R%2)g.cycles=k==8?V{3,3,5,5}:k==9?V(6,3):V(4,5);
 for(int l:{k,rnd(k+1)}){
 V ids(2*k);iota(ids.begin(),ids.end(),0);shuffle(ids.begin(),ids.end(),rng);
 for(int i=0;i<l;i++){g.u.push_back(ids[2*i]);g.v.push_back(ids[2*i+1]);g.w.push_back((C/k/2+1+rnd(50000))*2);}
 }
 if(g.weights().empty()){R--;continue;}
 int current=INT_MIN;
 for(int it=0;it<25000;it++){
 G z=g;
 for(int b=0;b<1+rnd(3);b++){
 int i=rnd(z.w.size());
 if(!rnd(14)){int j=rnd(z.w.size());if(z.u[i]!=z.v[j]&&z.u[j]!=z.v[i])swap(z.u[i],z.u[j]);}
 else{int delta=1<<rnd(19);z.w[i]+=2*(rnd(delta*2+1)-delta);}
 }
 V a=z.weights();if(a.empty())continue;
 valid++;int s=0,f=0;
 for(int j=0;j<3;j++){int v=bin(a,k,j);if(v>0)f++;
 s+=min(v,150000)+min(0,v)*2;}
 counts[f]++;s+=f*100000;
 if(f==3&&seen.insert(a).second){
 w=a;n=a.size();assert(n<=40&&accumulate(w.begin(),w.end(),0)==k*C);
 int m=repair(a,k);assert(m<100);
 full.assign(n,{});gen(0,C,0);assert(!exact((1ULL<<n)-1));
 cout<<k<<" "<<m;for(int x:w)cout<<" "<<x;cout<<"\n";}
 (void)(f==3&&rnd(50)==0);
 if(s>=current||exp((s-current)/(85000.*pow(.0001,(it%5000)/5000.)))>rnd(1000000)/1e6){current=s;g=z;}
 }
 }
 cerr<<k<<" "<<valid;for(int i:counts)cerr<<" "<<i;cerr<<" distinct "<<seen.size()<<endl;
}
int main(int argc,char**argv){k=atoi(argv[1]);run(k+14000);}
