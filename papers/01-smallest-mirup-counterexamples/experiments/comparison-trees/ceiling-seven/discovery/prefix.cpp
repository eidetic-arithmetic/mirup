#include "core.h"
atomic<long> nodes,alive;
vector<State> pool;
mutex mu;
ofstream cases("targets");
void go(const State&s,int depth){
 if(s.n>=42)return;
 if(!depth){pool.push_back(s);return;}
 if(++nodes%500000==0)cerr<<nodes<<" "<<alive<<" "<<clock()/1e6<<endl;
 if(!fits(s,-1,0,nullptr,true))return;
 cert.push_back(0);
 if(s.b.size()==H&&fits(s,0,0,nullptr,true)){
 cert.push_back(0);alive++;lock_guard<mutex> lock(mu);cases<<s.path<<"\n";}
 for(int j=0;j<=s.b.size()&&j<H;j++){
 if(j<s.b.size()&&s.b[j].size()==L)continue;
 State a=s;a.put(j);go(a,depth-1);}
}
ofstream pf("prefix.dat");
void flushp(string p){
 lock_guard<mutex> lock(mu);pf<<p<<" "<<cert.size();
 for(auto a:cert)pf<<" "<<a;pf<<"\n";cert.clear();
}
int main(){go({},12);flushp("-");cerr<<pool.size()<<endl;shuffle(pool.begin(),pool.end(),mt19937(10));
#pragma omp parallel for schedule(dynamic)
for(int i=0;i<pool.size();i++){try{go(pool[i],99);flushp(pool[i].path);}catch(...){lock_guard<mutex>lock(mu);cerr<<"error "<<pool[i].path<<endl;cert.clear();}}
cerr<<nodes<<" "<<alive<<" "<<clock()/1e6<<endl;}
