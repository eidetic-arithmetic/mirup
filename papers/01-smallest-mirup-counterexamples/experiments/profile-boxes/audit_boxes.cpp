// Independent replay using explicit lists. C++17. Do not compile with -DNDEBUG.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <string>
using namespace std;
#ifdef NDEBUG
#error Assertions required
#endif
using V=array<int,24>;
using Domain=vector<int>;
int L,r,q;
long long leaves=0,closed=0;
vector<V> profiles;
string text;
size_t pos=0;
void generate(int h,V positions){
    if(h<L){
        for(int i=(h?positions[h-1]:0);i<=q;i++){
            positions[h]=i;
            generate(h+1,positions);
        }
    }else{
        V v{};
        for(int j=0;j<q;j++)v[j]=count_if(positions.begin(),positions.begin()+L,[&](int i){return i<=j;});
        profiles.push_back(v);
    }
}
char get(){return text.at(pos++);}
int number(){
    bool neg=(text.at(pos)=='-');
    if(neg)pos++;
    assert(isdigit(text.at(pos)));
    long long n=0;
    while(isdigit(text.at(pos))){
        n=10*n+get()-'0'; assert(n<=100000000);
    }
    return neg?-n:n;
}
bool under(int i,const V& hi){
    for(int j=q-1;j>=0;--j)if(profiles[i][j]>hi[j])return false;
    return true;
}
void eraseUnder(Domain& a,const V& v){
    a.erase(remove_if(a.begin(),a.end(),[&](int i){return under(i,v);}),a.end());
}
bool filter(Domain& a,vector<Domain>& p){
    int n=p.size();
    assert(n<25);
    bool changed=true;
    while(changed){
        changed=false;
        vector<V> hi(n);
        for(int i=0;i<n;i++){
            if(p[i].empty())return false;
            for(int id:p[i])for(int j=0;j<q;j++)hi[i][j]=max(hi[i][j],profiles[id][j]);
        }
        for(int mask=0;mask<(1<<n);mask++){
            if(__builtin_popcount(mask)!=r-2)continue;
            V rem{};
            for(int j=0;j<q;j++)rem[j]=j+1;
            for(int i=0;i<n;i++)if(mask>>i&1)for(int j=0;j<q;j++)rem[j]-=hi[i][j];
            if(*min_element(rem.begin(),rem.begin()+q)<0)continue;
            eraseUnder(a,rem);
            for(int i=0;i<n;i++)if(!(mask>>i&1)){
                auto size=p[i].size();
                eraseUnder(p[i],rem);
                changed|=(size!=p[i].size());
            }
        }
    }
    return true;
}
void replay(Domain a, vector<Domain> p){
    assert(get()=='[');
    if(!filter(a,p)){
        int d=1;
        while(d){char c=get(); d+=(c=='[')-(c==']');}
        closed++;return;
    }
    int first=number(); assert(get()==',');
    int second=number(); assert(get()==',');
    if(text.at(pos)=='['){
        assert(first>=-1&&first<(int)p.size()&&second>=0&&second<(int)profiles.size());
        Domain& source=first<0?a:p[first];
        Domain in,out;
        for(int i:source)(under(i,profiles[second])?in:out).push_back(i);
        auto pp=p;
        if(first<0)pp.push_back(move(in));
        else pp[first]=move(in);
        replay(a,move(pp));assert(get()==',');
        source=move(out);
        replay(move(a),move(p));assert(get()==']');
    }else{
        int h=first;assert(h>0&&second>=0);
        V price{};price[0]=second;
        for(int j=1;j<q;j++){
            price[j]=number();assert(price[j]>=0);
            assert(get()==(j==q-1?']':','));
        }
        int64_t total=0;
        for(int j=0;j<q;j++)total+=int64_t(j+1)*price[j];
        auto cost=[&](int i){
            int64_t c=0;
            for(int j=0;j<q;j++)c+=int64_t(price[j])*profiles[i][j];
            return c;
        };
        for(int i:a)assert(cost(i)>=h);
        for(const auto& u:p){
            int64_t cheapest=h;
            for(int i:u)cheapest=min(cheapest,cost(i));
            total+=h-cheapest;
        }
        assert(total<int64_t(r)*h);
        leaves++;
    }
}
int main(int argc,char**argv){
    assert(argc==3);
    L=stoi(argv[1]);r=stoi(argv[2]);
    assert(L>=3&&L<=7&&r>=3&&r<=6);
    q=L*(r-1)-1;assert(q<=24);
    generate(0,V{});sort(profiles.begin(),profiles.end());
    ifstream in("box-"+to_string(L)+"-"+to_string(r)+".json");
    in>>text;char extra;assert(!(in>>extra));
    Domain a;
    for(int j=0;j<(int)profiles.size();j++)a.push_back(j);
    replay(move(a),{});
    assert(pos==text.size());
    cout<<L<<" "<<r<<" verified "<<leaves<<" bounds and "<<closed<<" empty cases\n";
}
