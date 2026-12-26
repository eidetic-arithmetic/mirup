#include <vector>
#include <cmath>
#include <algorithm>
using namespace std;
// Primal simplex with unit objective and positive RHS. The slacks form the initial basis.
extern "C" double solve(int d,int n,int p,const int* groups,const int* A, const int* ids,double* x,double* w) {
 int m=d+p, k=n+m+1;
 vector<double> M((m+1)*k);
 vector<int>B(m);
 auto row=[&](int i){return &M[i*k];};
 for(int i=0;i<m;i++){
  auto a=row(i);
  if(i<d){for(int j=0;j<n;j++)a[j]=A[ids[j]*d+i];a[k-1]=i+1;}
  else {for(int j=0;j<n;j++)if(groups[j]==i-d)a[j]=1;a[k-1]=1;}
  a[B[i]=n+i]=1;
 }
 auto c=row(m);
 for(int j=0;j<n;j++)c[j]=-1;
 for(int iter=0;iter<5000;iter++){
  int l=-1;
  for(int j=0;j<k-1;j++) if(c[j]<-1e-9 && (l<0||c[j]<c[l]-1e-9)){l=j;if(iter>150)break;}
  if(l<0){
   for(int i=0;i<m;i++) if(B[i]<n)x[B[i]]=row(i)[k-1];
   for(int i=0;i<d;i++)w[i]=c[n+i];
   return c[k-1];
  }
  int t=-1;
  double best=1e30;
  for(int i=0;i<m;i++){
   auto a=row(i);
   if(a[l]>1e-9){
    double y=a[k-1]/a[l];
    if(y<best-1e-9||(abs(y-best)<1e-9&&B[i]<B[t])){t=i;best=y;}
   }
  }
  if(t<0)return -1;
  B[t]=l;auto a=row(t);double q=1/a[l];
  for(int j=0;j<k;j++)a[j]*=q;
  for(int i=0;i<=m;i++)if(i!=t){
   auto b=row(i);double f=b[l];
   if(abs(f)>1e-12)for(int j=0;j<k;j++)b[j]-=f*a[j];
  }
 }
 return -1;
}
