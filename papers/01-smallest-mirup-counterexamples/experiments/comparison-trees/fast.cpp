#include <vector>
#include <cmath>
using namespace std;
extern "C" int solve(int m,int n,double *T,double *out) {
 // Dictionary rows w=rhs - A*x; last row contains negative reduced costs.
 vector<int> idx(m+n);
 for(int i=0;i<n+m;i++)idx[i]=i;
 int k=n+1;double *c=T+m*k;
 for(int it=0;it<1000;it++){
  int s=-1;
  for(int j=0;j<n;j++)if(c[j]<-1e-8&&(s<0||(it>=90?idx[j]<idx[s]:c[j]<c[s]-1e-8)))s=j;
  if(s<0){
   for(int i=0;i<m;i++)if(idx[n+i]<n)out[idx[n+i]]=T[i*k+n];
   for(int j=0;j<n;j++)if(idx[j]>=n)out[idx[j]]=c[j];
   return 1;
  }
  int b=-1;double u=1e60;
  for(int i=0;i<m;i++)if(T[k*i+s]>1e-8){
   double a=T[k*i+n]/T[k*i+s];
   if(a<u-1e-9 || (abs(a-u)<1e-9 && idx[n+i]<idx[n+b])){b=i;u=a;}
  }
  if(b<0)return 0;
  swap(idx[s],idx[n+b]);
  double *p=T+b*k;double inv=1/p[s];p[s]=1;
  for(int j=0;j<k;j++)p[j]*=inv;
  for(int i=0;i<=m;i++)if(i!=b){
   double *v=T+i*k;double a=v[s];
   if(abs(a)>1e-12){v[s]=0;for(int j=0;j<k;j++)v[j]-=a*p[j];}
  }
 }
 return 0;
}
