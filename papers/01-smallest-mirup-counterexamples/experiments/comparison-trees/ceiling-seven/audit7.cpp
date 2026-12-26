// Second implementation. Uses scaled item sizes directly and Pareto frontiers for prices.
#include <bits/stdc++.h>
using namespace std;
using List=vector<int>;
using Group=vector<List>;
using Z=int64_t;
using Row=array<Z,100>;
void require(bool b){if(!b)throw runtime_error("failed check");}
struct Tape{
 List a;size_t p=0;
 int get(){return a.at(p++);}
 int number(int maxval){int x=get();require(x>=0&&x<=maxval);return x;}
 List set_of_slots(int n){
 List v(number(6));for(int &i:v)i=number(n);require(is_sorted(v.begin(),v.end()));return v;}
};
using File=unordered_map<string,Tape>;
File parts,answers;
void load(string name,File &out){
 ifstream f(name);string key;int len;
 while(f>>key>>len){
 require(len>0&&len<200000000&&out.count(key)==0);
 auto&v=out[key].a;v.resize(len);for(int&i:v)f>>i;require(bool(f));
 }
 require(!out.empty());
}
Z lin,pr,pack,tests,visited,rej;
struct Context{
 Group opened,extra,bad;
 int r=0;
 // For each bin stage, only the latest skip survives. Reconstruct from the placement word.
 Context(string word){
 Group kept;
 for(char c:word){
 int dest=c-'0';
 for(int j=0;j<dest;j++)if(opened[j].size()<6){
 List v=opened[j];v.push_back(r);kept[j]=v;
 }
 if(opened.size()==dest){opened.emplace_back();kept.emplace_back();}
 else if(kept[dest].size()){bad.push_back(kept[dest]);kept[dest].clear();}
 opened[dest].push_back(r++);
 }
 for(auto &v:kept)if(v.size())bad.push_back(v);
 sort(bad.begin(),bad.end(),[](auto&a,auto&b){
 if(a.back()!=b.back())return a.back()<b.back();return a[0]<b[0];});
 }
 // s_i is 7 times the size, and load variables represent actual scaled terminal loads.
 void contradiction(Tape &t,int len,int tail,int omitted=0){
 require(len>0&&len<=5000);lin++;
 int n=r+max(tail,0);Row left{};Z right=0;bool strict=false;
 // Before rejection use excess variables U_j = final load + s_r - 7.
 for(int a=0;a<len;a++){
 int id=t.number(100000);Z m=t.number(100000000);require(m>0);
 bool found=false;
 for(auto list:{&opened,&extra,&bad}){
 if(id>=list->size()){id-=list->size();continue;}
 if(list==&bad){m=-m;strict=true;}
 for(int i:list->at(id))left.at(i)+=m;right+=7*m;found=true;break;
 }
 if(found)continue;
 if(id==0){left[n]-=m;right-=m;strict=true;}
 else if(id==1){left[n]+=m;right+=7*m;}
 else if(id-2<opened.size()){
 int j=id-2;
 if(tail<0)left[n+j+1]-=m;else{strict=true;m=-m;}
 left[r]+=m;for(int i:opened[j])left[i]+=m;right+=7*m;
 }else{
 require(id==int(opened.size())+2);
 if(tail<0){
 for(int j=0;j<opened.size();j++)left[n+j+1]+=m;
 left[r]-=7*m;right-=7*m;strict=true;
 }else{
 right+=(49-omitted)*m;
 for(int i=0;i<=n;i++)left[i]+=m;
 if(omitted)strict=true;
 }
 }
 }
 for(int j=n+1;j<100;j++)require(left[j]>=0);
 for(int i=1;i<=n;i++)left[i]+=left[i-1];
 for(int i=0;i<=n;i++)require(left[i]>=0);
 require(left[n]>right||(left[n]==right&&strict));
 }
 using A=array<int,6>;
 static bool smaller(const A&x,const A&y){for(int j=0;j<6;j++)if(x[j]>y[j])return false;return true;}
 void prices(Tape &t,int n){
 pr++;vector<Z> price(n+2);Z demand=0;
 for(int i=0;i<=n;i++)price[i]=t.number(INT_MAX);
 for(int i=n;i>=0;i--){price[i]+=price[i+1];demand+=price[i];}
 Group deny=bad;
 for(auto v:opened){v.push_back(r);deny.push_back(v);}
 // Extend each candidate by dummy zero-price indices n+1 up to length six.
 // Start at the all-zero tuple. Escaping a forbidden tuple requires exceeding
 // its index in at least one position. Keep just the minimal ways to do so.
 vector<A> frontier(1);
 for(auto&v:deny){
 if(v.size()>6)continue;
 vector<A> next;
 for(auto x:frontier){
 bool escaped=false;
 for(int j=0;j<v.size();j++)if(x[j]>v[j])escaped=true;
 if(escaped){next.push_back(x);continue;}
 for(int j=0;j<v.size();j++){
 A y=x;for(int k=j;k<6;k++)y[k]=max(y[k],v[j]+1);
 next.push_back(y);
 }
 }
 sort(next.begin(),next.end());frontier.clear();
 for(auto&y:next){
 bool redundant=false;
 for(auto&x:frontier)if(smaller(x,y)){redundant=true;break;}
 if(!redundant)frontier.push_back(y);
 }
 }
 for(auto&x:frontier){Z cost=0;for(int i:x)cost+=price.at(i);require(7*cost<demand);}
 }
 void proof(Tape&t,int tail){
 int tag=t.get(),n=r+tail;
 if(tag>0)return contradiction(t,tag,tail);
 if(tag==-1)return prices(t,n);
 if(tag==-2){
 tests++;List q=t.set_of_slots(n);extra.push_back(q);proof(t,tail);extra.pop_back();
 bad.push_back(q);proof(t,tail);bad.pop_back();return;
 }
 require(tag==-3);pack++;
 set<int> seen;
 for(int j=0;j<8;j++){
 List q=t.set_of_slots(n);for(int i:q)require(seen.insert(i).second);
 bad.push_back(q);contradiction(t,t.get(),tail);bad.pop_back();
 }
 require(seen.size()==n+1);
 }
 void terminal(Tape&t){
 rej++;int tag=t.get();
 if(tag==-1)return prices(t,r);
 require(tag==-4);int limit=t.number(42);require(limit>0);
 for(int a=0;a<limit;a++)proof(t,a);
 contradiction(t,t.get(),0,limit);
 }
};
void walk(string key,Tape&data){
 if(key.length()>=42)return;
 visited++;Context c(key);
 int u=data.get();if(u!=0)return c.contradiction(data,u,-1);
 int used=c.opened.size();
 if(used==8){
 u=data.get();
 if(u)c.contradiction(data,u,0);
 else c.terminal(answers.at(key));
 }
 for(int i=0;i<=min(7,used);i++)if(i==used||c.opened[i].size()<6){
 string child=key+char('0'+i);
 walk(child,child.length()==12?parts.at(child):data);
 }
}
int main(){
 load("prefix.dat",parts);load("tails.dat",answers);walk("",parts.at("-"));
 for(auto ptr:{&parts,&answers})for(auto&[key,t]:*ptr)require(t.p==t.a.size());
 cout<<"OK nodes="<<visited<<" rejection="<<rej<<" linear="<<lin<<" prices="<<pr<<" repairs="<<pack<<" splits="<<tests<<endl;
}
