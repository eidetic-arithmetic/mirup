"""Convert box-L-r.json to the text format read by the Lean checker (formal/data/box-L-r.cert)."""
import json,sys
from itertools import combinations_with_replacement
sys.setrecursionlimit(100000)
L,r,src,dst=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],sys.argv[4]
Q=L*(r-1)-1
prof=[''.join(map(str,v)) for v in combinations_with_replacement(range(L+1),Q)]
out=[]
def go(t):
    if len(t)==4:
        j,u,y,n=t; out.append(f'{j+1} {prof[u]}'); go(y); go(n)
    else:
        assert len(t)==Q+1; out.append('L '+' '.join(map(str,t)))
go(json.load(open(src)))
open(dst,'w',newline='\n').write('\n'.join(out)+'\n')
