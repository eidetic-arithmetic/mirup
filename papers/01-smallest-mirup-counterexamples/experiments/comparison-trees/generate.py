"""Optional certificate discovery. Run in a scratch directory with fast.so.
A failed search has no proof meaning. Verify the saved tree independently.
"""
import sys,time,json,math,ctypes as ct
import numpy as np
from fractions import Fraction
from collections import Counter
k=int(sys.argv[1]);H=k+1;L=k-1
start=time.time()
cnt=Counter()
solve=ct.CDLL('./fast.so').solve
def simplex(T):
 m,n=T.shape;m-=1;n-=1
 z=np.zeros(m+n)
 if not solve(m,n,ct.c_void_p(T.ctypes.data),ct.c_void_p(z.ctypes.data)):raise ValueError("simplex")
 return T[m,n],z[:n],z[n:]
def ints(y):
 a=[Fraction(float(z)).limit_denominator(1000000) if z>1e-8 else Fraction(0) for z in y]
 d=math.lcm(*(z.denominator for z in a))
 return [int(d*z) for z in a]
dummy=extra=strategy=0
def lp(n,b,F,G,last,want=False):
 # n-extra is the rejection index. n is the last explicit item index.
 # dummy counts items beyond it, each charged at least 1/k in volume.
 C=n+H+1
 T=np.zeros((n+len(F)+len(G)+1+len(b)+H+1+last*H+2,C+3))
 h=0
 for i in range(n):
  T[h,i+1]=1;T[h,i]=-1;h+=1
 for f in F:
  for i in f:T[h,i]+=1
  T[h,C]=-1;h+=1
 for g in G:
  for i in g:T[h,i]-=1
  T[h,C]=T[h,C+1]=1;h+=1
 T[h,n]=-k;T[h,C]=T[h,C+1]=1;h+=1
 for j in range(H):
  if j<len(b):
   for i in b[j]:T[h,i]=1
   T[h,n+1+j]=-1;h+=1
  T[h,n-extra]=T[h,n+1+j]=-1;T[h,C]=T[h,C+1]=1;h+=1
 T[h,n-extra:C]=1;T[h,C]=-k+dummy/k;T[h,C+1]=int(dummy>0);h+=1
 if last:
  for a in b:
   for i in a:T[h,i]=-1
   T[h,n-extra]=-1;T[h,C]=T[h,C+1]=1;h+=1
 T[h,C]=T[h,-1]=1;T[h+1,C+1]=-1
 if want and strategy==2:
  U=T.copy()
  U[:h,C+1]=1.
  val,x0,_=simplex(U)
  if val>1e-7:return x0[:n+1]/x0[C]
 v,x,y=simplex(T)
 if v>1e-7:return (x[:n+1]/x[C] if want else None)
 coeff=ints(y[:h])
 return [0]+[a for i,z in enumerate(coeff) if z for a in (i,z)]
def maximal(n,G):
 # Maintain the undominated tuples that avoid each forbidden prefix.
 G=sorted(set(G),key=lambda g:(len(g),tuple(-i for i in g)))
 G=[g for i,g in enumerate(G) if not any(all(x<=y for x,y in zip(g,t)) for t in G[:i])]
 W={(0,)*L}
 for g in G:
  if len(g)>L:continue
  T=set()
  for p in W:
   if any(a>b0 for a,b0 in zip(p,g)):T.add(p);continue
   for j,q in enumerate(g):
    T.add(p[:j]+tuple(max(c,q+1) for c in p[j:]))
  if len(T)>len(W):
   W=set()
   for p in sorted(T):
    if not any(all(a<=u for a,u in zip(t,p)) for t in W):W.add(p)
  else:W=T
 return sorted(tuple(a for a in p if a<=n) for p in W)
def finish(n,b,F,G,depth=0):
 # Seek a nonincreasing price vector, or ask for another bin comparison.
 cnt['finish']+=1
 cnt['pc']+=1
 if cnt['pc']>(180,1500,6000)[strategy]:raise RuntimeError('limit')
 if cnt['finish']%200==0: print(cnt,time.time()-start,depth,flush=True)
 pp=maximal(n,G)
 T=np.zeros((len(pp)+1,n+2))
 for j,p in enumerate(pp):
  for i in p:T[j,i]+=1
 T[:-1,:-1]=T[:-1,:-1].cumsum(axis=1);T[:-1,-1]=1
 T[-1,:-1]=-np.arange(1,n+2)
 val,w,x=simplex(T)
 if val>k+1e-7:
  cnt['dual']+=1
  return [1]+ints(w)
 pset=[pp[i] for i in np.argsort(-x) if x[i]>1e-7 and pp[i] not in F]
 if lp(n,b,F+tuple(pset),G,True) is None:
  raise ValueError('pricing alone did not resolve this witness')
 for p in pset:
  a=lp(n,b,F+(p,),G,True)
  if a is not None:
   for i in range(len(p)-1,-1,-1):
    low=p[i];hi=1+(n if i==len(p)-1 else p[i+1])
    while hi-low>1:
     mid=(hi+low)//2
     q=p[:i]+(mid,)+p[i+1:]
     c=lp(n,b,F+(q,),G,True)
     if c:a=c;p=q;low=mid
     else:hi=mid
   return [2,p,a,finish(n,b,F,G+(p,),depth+1)]
 p=max(pset,key=lambda u:(u[-1]-u[0],sum(u))) if strategy==1 else pset[0]
 return [2,p,pack(n,b,F+(p,),G),pack(n,b,F,G+(p,))]
def pack(n,b,F,G,depth=0):
 global dummy
 cnt['pack']+=1
 cnt['pc']+=1
 if cnt['pc']>(180,1500,6000)[strategy]:raise RuntimeError('limit')
 if cnt['pack']%1000==0:print(cnt,time.time()-start,depth,flush=True)
 if depth>100:raise RuntimeError()
 vals=lp(n,b,F,G,True,True)
 if isinstance(vals,list):return vals
 # mix bins to minimize worst load
 inds=list(range(n+1))+[n]*dummy
 import random
 rng=random.Random(120 if strategy else 43)
 options=[]
 for it in range((5,9,3)[strategy]):
  bins=[[] for _ in b]; loads=[0.]*H
  seq=list(inds)
  if it:
   seq.sort(key=lambda i: -vals[i]*(1+rng.random()*0.6))
  for i in seq:
   j=min(range(H),key=lambda j:loads[j])
   bins[j].append(i);loads[j]+=vals[i]
  for _ in range(8):
   j=max(range(H),key=lambda j:loads[j])
   m=loads[j]
   best=(-1,None)
   for h in range(H):
    if h==j:continue
    for u in bins[j]:
     for v in bins[h]+[None]:
      delta=vals[u]-(vals[v] if v is not None else 0)
      gain=min(delta,m-loads[h]-delta)
      if gain>best[0]:best=(gain,(h,u,v,delta))
   if best[0]<1e-7:break
   h,u,v,delta=best[1]
   bins[h].append(u);bins[j].remove(u)
   if v is not None: bins[j].append(v);bins[h].remove(v)
   loads[j]-=delta;loads[h]+=delta
  if max(loads)<=1+1e-7:
   options.append((max(loads),tuple(tuple(sorted(a)) for a in bins)))
   if max(loads)<.94:break
 if not options:
  if strategy!=2:return finish(n,b,F,G)
  # Search a packing for the numerical witness.

  steps=0
  cells=[[] for _ in b];loads=[0.]*H
  def rec(i):
   nonlocal steps
   steps+=1
   if steps>2500:return False
   if i>n:return True
   seen=set()
   for j in sorted(range(H),key=lambda j:-loads[j]):
    tag=round(loads[j],7)
    if tag in seen or loads[j]+vals[i]>1+1e-7:continue
    seen.add(tag)
    loads[j]+=vals[i];cells[j].append(i)
    if rec(i+1):return True
    loads[j]-=vals[i];cells[j].pop()
   return False
  if rec(0):options=[(max(loads),tuple(tuple(a) for a in cells))]
  else:return finish(n,b,F,G)
 cells=min(options)[1]
 uncertain=[];proof=[]
 for p in cells:
  a=lp(n,b,F,G+(p,),True)
  proof.append(a)
  if not a:uncertain.append(p)
 if not uncertain:return [4,cells,proof]
 p=max(uncertain,key=lambda p:sum(vals[i] for i in p))
 return [2,p,pack(n,b,F+(p,),G,depth+1),pack(n,b,F,G+(p,),depth+1)]
def handle(n,b,F,G):
 global dummy,extra,strategy
 G=G+tuple(a+(n,) for a in b if len(a)<L)
 if k==5:return finish(n,b,F,G)
 for strategy in range(3):
  cnt['pc']=0
  ans=[6 if strategy else 5]
  try:
   for tail in range(k*L+1):
    dummy=tail
    a=lp(n,b,F,G,True)
    if a:
     ans.append(a)
     return ans
    if strategy:
     extra=tail
     dummy=0
    ans.append(pack(n+extra,b,F,G))
    extra=0
  except (RuntimeError,ValueError):
   if strategy==2:raise
  finally:
   dummy=extra=0
 raise RuntimeError('No termination bound')

def go(n,b,F,G):
 cnt['nodes']+=1
 if cnt['nodes']%1000==0:print(cnt,time.time()-start,flush=True)
 if n>=k*L:return []
 proof=lp(n,b,F,G,False)
 if proof:return proof
 ans=[3]
 if len(b)==H:
  proof=lp(n,b,F,G,True)
  if not proof:
   cnt['alive']+=1
   ans.append(handle(n,b,F,G))
  else:ans.append(proof)
 for j,a in enumerate(b):
  if len(a)==L:continue
  ans.append(go(n+1,b[:j]+(a+(n,),)+b[j+1:],F+(a+(n,),),G))
  G=G+(a+(n,),)
 if len(b)<H:ans.append(go(n+1,b+((n,),),F+((n,),),G))
 return ans
tree=go(0,(),(),())
print(cnt,time.time()-start)
open(f'new{k}.json','w').write(json.dumps(tree,separators=(',',':')))
