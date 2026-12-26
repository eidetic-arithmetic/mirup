"""Integer checker for profile-box proofs. Requires only the Python standard library.

Usage: verify_boxes.py [L r]. Without arguments it checks every certificate in this directory.
"""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
import json
from pathlib import Path
import sys
sys.setrecursionlimit(20000)

def require(condition):
    if not condition:
        raise ValueError("invalid certificate")

def check(L,r):
    e=tuple(range(1,L*(r-1)))
    profiles=list(combinations_with_replacement(range(L+1),len(e)))
    N=len(profiles)
    full=(1<<N)-1
    le=[[sum(1<<i for i,v in enumerate(profiles) if v[q]<=a)
         for a in range(L)] for q in range(len(e))]
    def down(v):
        s=full
        for j,x in enumerate(v):
            if x<0:return 0
            if x<L:s &= le[j][x]
        return s
    boxes=[down(v) for v in profiles]
    # The table up[i] is the set of profiles dominating i.
    def up_set(v):
        s=full
        for j,x in enumerate(v):
            if x:s &= ~le[j][x-1]
        return s
    up=[up_set(v) for v in profiles]
    @lru_cache(20000)
    def minima(s):
        ans=[]
        while s:
            i=(s&-s).bit_length()-1
            ans.append(profiles[i])
            s &= ~up[i]
        return ans
    @lru_cache(20000)
    def envelope(s):
        require(s!=0)
        return tuple(next((a for a,t in enumerate(row) if s&~t==0),L) for row in le)
    @lru_cache(30000)
    def completions(t):
        return down([a-sum(rest) for a,*rest in zip(e,*t)])

    def visit(node,s,p):
        # Each reserved position denotes one distinct copy. Remove values
        # which would complete a fitting choice with r-2 other positions.
        n=len(p)
        while True:
            if any(not x for x in p):return (0,1)
            hi=list(map(envelope,p))
            changed=False
            for group in combinations(range(n),r-2):
                forbidden=completions(tuple(hi[i] for i in group))
                s &= ~forbidden
                for j in range(n):
                    if j not in group and p[j]&forbidden:
                        p[j] &= ~forbidden
                        changed=True
            if not changed:break
        require(type(node)==list)
        if len(node)==4:
            j,u,yes,no=node
            require(type(j)==type(u)==int and -1<=j<n and 0<=u<N)
            b=boxes[u]
            if j==-1:
                # Some remaining copy belongs to the box, or none does.
                a,b1=visit(yes,s,p+[s&b])
                c,d=visit(no,s&~b,p)
            else:
                a,b1=visit(yes,s,p[:j]+[p[j]&b]+p[j+1:])
                p[j]&=~b
                c,d=visit(no,s,p)
            return (a+c,b1+d)
        require(len(node)==len(e)+1 and all(type(x)==int and x>=0 for x in node))
        h,*w=node
        require(h>0)
        nz=[(j,x) for j,x in enumerate(w) if x]
        def price(v):
            return sum(v[j]*x for j,x in nz)
        require(all(price(v)>=h for v in minima(s)))
        upper=price(e)+sum(max(0,h-min(map(price,minima(t)))) for t in p)
        require(upper<r*h)
        return (1,0)
    path=Path(__file__).with_name(f'box-{L}-{r}.json')
    a,b=visit(json.loads(path.read_text()),full,[])
    print((L,r),N,'profiles,',a,'integer bounds,',b,'contradictions. OK',flush=True)
    for cache in (minima,envelope,completions):cache.cache_clear()

if __name__=='__main__':
    if len(sys.argv)>1:check(*map(int,sys.argv[1:]))
    else:
        for case in [(7,3),(3,5),(3,6)]:check(*case)
