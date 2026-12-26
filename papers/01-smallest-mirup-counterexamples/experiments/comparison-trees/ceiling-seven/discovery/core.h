#include<bits/stdc++.h>
#include "fast.cpp"
using V=vector<int>;using B=vector<V>;
const int K=7,H=8,L=6;
using D=double;
struct State {
 B b,F,G;
 int n=0; string path;
 void put(int j){
 for(int i=0;i<j;i++)if(b[i].size()<L){
 V a=b[i];a.push_back(n);
 for(auto it=G.begin();it!=G.end();++it)if(it->size()==a.size()&&equal(a.begin(),a.end()-1,it->begin())){G.erase(it);break;}
 G.push_back(a);}
 if(j==b.size())b.emplace_back();
 b[j].push_back(n++);path+=char(48+j);
 }
};
using Iter=vector<int>;
thread_local Iter cert;
thread_local long misses;
bool record(const vector<double>&A,const vector<double>&z,int m,int R){
 int W=R+1; int M=R-1;
 long long d=1;
 for(int i=0;i<m-1;i++){
 double a=z[R+i];if(a<1e-9)continue;
 if(a>1e6)return false;
 int j=1;for(;j<50000;j++)if(abs(a*j-round(a*j))<1e-6)break;
 d=lcm(d,(long long)j);if(j==50000||d>10000000)return false;
 }
 vector<long long> v(R);
 int from=cert.size();cert.push_back(0);
 for(int i=0;i<m-1;i++){
 long long a=llround(z[R+i]*d);if(a<=0)continue;
 if(a>100000000){cert.resize(from);return false;}
 cert.push_back(i);cert.push_back(a);cert[from]++;
 for(int j=0;j<R;j++)v[j]+=a*llround(A[i*W+j]);
 }
 if(v[M]>0&&*min_element(v.begin(),v.end())>=0)return true;
 cert.resize(from);return false;
}
bool fits(const State &s,int tail=-1,int dummy=0,vector<double>* vals=nullptr,bool save=false){
 auto &b=s.b;int r=s.n,n=r+max(0,tail),h=b.size();
 int C=n+1+(tail<0?h:0),M=C+1,R=M+1,W=R+1;
 vector<double>T;T.reserve((s.G.size()+s.F.size()+3*h+8)*W);
 auto row=[&](){T.resize(T.size()+W);return &T[T.size()-W];};
 auto pat=[&](const V&a,int sign,int t=-1){
 auto p=row();for(int i:a)p[i]+=sign;
 if(t>=0)p[t]+=sign;
 for(int i=1;i<=n;i++)p[i]+=p[i-1];
 p[C]=p[n]-K*sign;if(sign<0)p[M]=1;return p;};
 for(auto &a:b)pat(a,1);
 for(auto &a:s.F)pat(a,1);
 for(auto &a:s.G)pat(a,-1);
 auto p=row();p[n]=-1;p[M]=1;
 pat(V{n},1);
 if(tail<0){
 for(int i=0;i<h;i++)pat(b[i],1,n)[n+1+i]=-1;
 p=row();p[n]=-K;
 for(int i=0;i<h;i++)p[n+1+i]=1;
 p[M]=1;
 }else{
 for(auto &a:b)pat(a,-1,r);
 p=row();for(int i=0;i<=n;i++)p[i]=i+1;
 p[C]=n+1+dummy-K*K;if(dummy)p[M]=1;
 }
 p=row();p[C]=p[R]=1;row()[M]=-1;
 int m=T.size()/W-1;
 vector<double> z(m+R);
 vector<double>A;if(save)A=T;
 if(!solve(m,R,T.data(),z.data()))throw runtime_error("lp");
 if(T.back()<1e-7){
 if(!save||record(A,z,m,R))return false;
 misses++;throw runtime_error("proof");
 }
 if(vals){vals->resize(n+1);double u=1;for(int i=n;i>=0;i--)(*vals)[i]=(u+=z[i]/z[C]);}
 return true;
}
