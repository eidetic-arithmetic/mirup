from fractions import Fraction as F
from itertools import accumulate,combinations,combinations_with_replacement
from math import comb
W=[4410,3780,2940,2205,1764,1470,1260,1140,1050,980,420,252,180]
b=[1,4,4,3,4,5,5,6,7,8,14,3,5]
def vector(s):return [s.count(i) for i in '123456789ABCD']
A=list(map(vector,'33BBBBBBB 22CCCCC 777777BBB 55555 22BBB AAAAAAAAA 99999999B 22DDDDDDD 11 666666 8888888BB 333 4444'.split()))
y=list(map(F,'41/1960 2/5 1/6 1/5 11/35 1/9 1/8 2/7 1/2 1/6 1/7 313/980 1/4'.split()))
def dot(a,v):return sum(i*j for i,j in zip(a,v))
assert all(dot(W,c)==8820 for c in A)
assert all(0<v<1 for v in y)
assert [dot(row,[1-v for v in y]) for row in zip(*A)]==b
assert sum(y)==F(26483,8820) and F(dot(W,b),8820)==13-sum(y)==F(88177,8820)
def det(a):
    a=[list(map(F,v)) for v in a];d=1
    for i in range(len(a)):
        j=next(j for j in range(i,len(a)) if a[j][i])
        if i!=j:
            a[i],a[j]=a[j],a[i];d=-d
        d*=a[i][i]
        for j in range(i+1,len(a)):
            t=a[j][i]/a[i][i]
            a[j]=[x-t*z for x,z in zip(a[j],a[i])]
    return d
assert det(A)==-1066867200
B=[list(accumulate(c)) for c in A]
D=list(accumulate(b))
E=[sum(row)-d for row,d in zip(zip(*B),D)]
assert E==[1,3,4,5,6,7,8,9,10,11,13,15,17]
V=[[max([0]+[u for u,e in zip(c,E) if e<=q]) for q in range(1,18)] for c in B]
assert all(v==sorted(v) and 0<=min(v)<=max(v)<=9 for v in V)
assert all(dot(row,y)<=q for q,row in enumerate(zip(*V),1))
assert all(any(x+z>q for q,(x,z) in enumerate(zip(a,c),1)) for a,c in combinations(V,2))
def covers(J):
    return all(sum(B[i][h] for i in J)>=D[h] for h in (12,9,8,7,6,5,4,3,2,1,0,10,11))
count=0
for J in combinations_with_replacement(range(13),11):
    assert not covers(J)
    count+=1
assert count==comb(23,11)
assert covers([0,0,0,1,1,2,2,2,2,3,8,9])
packing='7788888BD 558999A 456ABBBBDDDD 447999 36666 335BCCC 27AAABB 27AAABB 22BBB 139B'.split()
assert [sum(v) for v in zip(*map(vector,packing))]==b
assert all(dot(W,vector(p))<=8820 for p in packing)
print('LP',F(dot(W,b),8820),'OPT',len(packing),'profile mass',sum(y))
