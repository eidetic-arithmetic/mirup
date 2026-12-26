"""Verify every branch using only integer arithmetic (standard Python)."""
from pathlib import Path
from collections import Counter
import sys,json

def check(b):
    if not b:raise ValueError("invalid certificate")

def verify(k):
    T=json.loads((Path(__file__).resolve().parents[4]/'formal'/'data'/f'ffd{k}.json').read_text())
    H=k+1
    L=k-1
    stats=Counter()

    def linear(node,n,b,F,G,last,dummy=0):
        # Sum nonnegative multiples of inequalities of the form lhs <= rhs.
        # Variable numbers n+1,...,n+H are the ultimate bin loads.
        check(len(node)%2==1 and all(type(a)==int and a>=0 for a in node))
        rows=[]
        rejected=sum(map(len,b))
        def add(pos,neg=(),rhs=0,strict=False):
            rows.append((pos,neg,rhs,strict))
        for i in range(n):add([i+1],[i])
        for f in F:add(f,[],1)
        for g in G:add([],g,-1,True)
        add([],[n]*k,-1,True)
        for j in range(H):
            if j<len(b):add(b[j],[n+1+j])
            add([],[rejected,n+1+j],-1,True)
        add(list(range(rejected,n+H+1))*k,[],k*k-dummy,dummy>0)
        if last:
            for a in b:add([],a+(rejected,),-1,True)
        v=[0]*(n+1+H)
        R=0
        strict=False
        for j,w in zip(node[1::2],node[2::2]):
            if j!=n+len(F)+len(G)+1+len(b)+H:w*=k
            pos,neg,r,s=rows[j]
            for i in pos:v[i]+=w
            for i in neg:v[i]-=w
            R+=w*r
            if s and w>0:strict=True
        check(min(v)>=0 and (R<0 or (R==0 and strict)))
        stats['linear']+=1

    def prices(node,n,G):
        check(len(node)==n+2 and all(type(t)==int and t>=0 for t in node))
        p=[sum(node[i+1:]) for i in range(n+1)]
        mass=sum(p)
        check(mass>0)
        # Active forbidden sequences have been dominated by all indices
        # selected so far. Finishing one of them makes this branch impossible.
        def scan(first,depth,cost,active):
            check(k*cost<mass)
            for i in range(first,n+1):
                if k*(cost+(L-depth)*p[i])<mass:break
                still=[g for g in active if i<=g[depth]]
                if any(len(g)==depth+1 for g in still):continue
                scan(i,depth+1,cost+p[i],still)
        scan(0,0,0,G)
        stats['price']+=1

    def final(node,n,b,F,G,dummy=0,tail_known=False):
        if node[0]==0:
            linear(node,n,b,F,G,True,dummy)
        elif node[0]==4:
            check(tail_known)
            tag,cells,proof=node
            check(len(cells)==len(proof)==H)
            check(sorted(i for a in cells for i in a)==list(range(n+1))+[n]*dummy)
            for a,c in zip(cells,proof):
                check(c[0]==0)
                linear(c,n,b,F,G+(tuple(a),),True,dummy)
            stats['packing']+=1
        elif node[0]==1:
            prices(node,n,G)
        else:
            tag,p,yes,no=node
            check(tag==2 and 0<len(p)<=L and sorted(p)==p)
            check(all(type(i)==int and 0<=i<=n for i in p))
            final(yes,n,b,F+(tuple(p),),G,dummy,tail_known)
            final(no,n,b,F,G+(tuple(p),),dummy,tail_known)

    def visit(node,n,b,F,G):
        stats['prefixes']+=1
        if n>=k*L:
            check(node==[])
            return
        if node[0]==0:
            linear(node,n,b,F,G,False)
            return
        check(node[0]==3)
        children=iter(node[1:])
        if len(b)==H:
            fail=next(children)
            if fail[0]==0:linear(fail,n,b,F,G,True)
            else:
                stats['refined']+=1
                GG=G+tuple(a+(n,) for a in b if len(a)<L)
                if fail[0]==6:
                    check(len(fail)>=2 and fail[-1][0]==0)
                    for d,part in enumerate(fail[1:-1]):
                        final(part,n+d,b,F,GG,0,True)
                    linear(fail[-1],n,b,F,GG,True,len(fail)-2)
                elif fail[0]==5:
                    check(len(fail)>=2 and fail[-1][0]==0)
                    for d,part in enumerate(fail[1:]):
                        final(part,n,b,F,GG,d,True)
                else:final(fail,n,b,F,GG)
        for j,a in enumerate(b):
            if len(a)==L:continue
            more=a+(n,)
            visit(next(children),n+1,b[:j]+(more,)+b[j+1:],F+(more,),G)
            G=G+(more,)
        if len(b)<H:visit(next(children),n+1,b+((n,),),F+((n,),),G)
        check(list(children)==[])
    visit(T,0,(),(),())
    print('Verified',k,dict(stats))

if __name__=='__main__':verify(int(sys.argv[1]) if len(sys.argv)>1 else 5)
