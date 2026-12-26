#include<bits/stdc++.h>
using namespace std;
constexpr int Q=15;
using Row=array<int,Q>;
using Set=vector<Row>;
struct Box{Row max; Set min;};
int countLeaf=0;
bool below(Row a,Row b){for(int i=0;i<Q;i++)if(a[i]>b[i])return false;return true;}
void forbid(Box& d,Row lim){
 Set z;
 for(auto &v:d.min){
 if(!below(v,lim))z.push_back(v);
 else for(int i=0;i<Q;i++)if(lim[i]<d.max[i]){
 Row y=v;for(int j=i;j<Q;j++)y[j]=max(y[j],lim[i]+1);
 z.push_back(y);}
 }
 sort(z.begin(),z.end());
 d.min.clear();
 for(auto &v:z)if(none_of(d.min.begin(),d.min.end(),[&](Row a){return below(a,v);}))d.min.push_back(v);
}
void verify(vector<Box>d){
 int n=d.size()-1;
 for(int i=1;i<=n;i++){
 Row u{};
 for(int k=0;k<Q;k++)u[k]=k+1-d[i].max[k];
 for(int b=0;b<=n;b++)if(b!=i)forbid(d[b],u);
 }
 string tag;cin>>tag;assert(cin);
 if(tag=="X"){assert(any_of(d.begin()+1,d.end(),[](auto&b){return b.min.empty();}));return;}
 if(tag=="L"){
 countLeaf++;
 long long cost=0,h=100000000;Row p{};
 for(int i=0;i<Q;i++){cin>>p[i];assert(cin&&p[i]>=0&&p[i]<=100000000);cost+=(i+1LL)*p[i];}
 auto low=[&](Box&a){
 long long ans=1e15;
 for(auto &b:a.min){long long u=0;for(int i=0;i<Q;i++)u+=1LL*b[i]*p[i];ans=min(ans,u);}return ans;};
 h=min(h,low(d[0]));
 for(int i=1;i<=n;i++)cost+=max(0LL,h-low(d[i]));
 assert(cost<3*h);return;
 }
 int k=stoi(tag);string s;cin>>s;assert(k>=0&&k<=n&&s.size()==Q);
 Row u{};for(int i=0;i<Q;i++){u[i]=s[i]-'0';assert(u[i]>=0&&u[i]<=8&&(!i||u[i]>=u[i-1]));}
 auto yes=d;if(k==0)yes.push_back(d.front());
 auto &b=yes[k?k:n+1];for(int i=0;i<Q;i++)b.max[i]=min(b.max[i],u[i]);
 erase_if(b.min,[&](auto &v){return !below(v,u);});
 verify(move(yes));forbid(d[k],u);verify(move(d));
}
int main(){
 Row hi{};hi.fill(8);verify({{hi,{Row{}}}});string s;assert(!(cin>>s));cout<<"OK "<<countLeaf<<endl;}
