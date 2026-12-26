"""Optional proof search. Compile box.cpp to box.so before running.
Floating point directs search only. Always replay with verify_boxes.py.
"""
import ctypes as ct
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
import json
import math
import sys
import numpy as np

sys.setrecursionlimit(10000)
L, r = map(int, sys.argv[1:])
# For the four-copy search, use all reserved positions and prefer wider boxes.
wide = (L, r) in [(4, 5), (3, 6)]
budget = tuple(range(1, L*(r-1)))
profiles = list(combinations_with_replacement(range(L+1), len(budget)))
index = {v:i for i,v in enumerate(profiles)}
full = (1 << len(profiles)) - 1
bits = [[sum(1 << i for i,v in enumerate(profiles) if v[j] <= b)
         for b in range(L)] for j in range(len(budget))]

def down(v):
    mask = full
    for j,a in enumerate(v):
        if a < 0:
            return 0
        if a < L:
            mask &= bits[j][a]
    return mask

boxes = list(map(down, profiles))

@lru_cache(None)
def upward(i):
    mask = full
    for j,a in enumerate(profiles[i]):
        if a:
            mask &= ~bits[j][a-1]
    return mask

@lru_cache(200000)
def completions(ids):
    return down(b - sum(profiles[i][j] for i in ids)
                for j,b in enumerate(budget))

def cap(v):
    # Greatest nondecreasing profile bounded by v.
    a = L
    result = []
    for x in reversed(v):
        a = min(a, x)
        result.append(a)
    return index[tuple(reversed(result))]

@lru_cache(10000)
def minima(mask):
    result = []
    while mask:
        i = (mask & -mask).bit_length()-1
        result.append(i)
        mask &= ~upward(i)
    return result

@lru_cache(10000)
def upper(mask):
    return index[tuple(next((a for a,b in enumerate(row) if not mask & ~b), L)
                       for row in bits)]

solve = ct.CDLL('./box.so').solve
solve.restype = ct.c_double
matrix = np.array(profiles, dtype=np.int32)
ptr = ct.c_void_p(matrix.ctypes.data)
calls = 0

def search(S, P=()):
    global calls
    calls += 1
    if calls % 25000 == 0:
        print(calls, 'nodes', flush=True)
    n = len(P)
    bounds = tuple(map(upper, P))
    for group in combinations(range(n), r-2):
        excluded = completions(tuple(sorted(bounds[j] for j in group)))
        S &= ~excluded
        for j in range(n):
            if j not in group and P[j] & excluded:
                if P[j] & ~excluded == 0:
                    return []
                return search(S, P[:j]+(P[j] & ~excluded,)+P[j+1:])
    if S == 0 and n < r:
        return [1]+[0]*len(budget)
    if S & 1:
        # Unlimited copies of the all-zero profile give an unbounded LP.
        free = [(-1,0)]
        reserved = [(j,minima(u)[0]) for j,u in enumerate(P)]
    else:
        # One variable per minimal profile in each domain. Charge all variables
        # from the same reserved domain against one common unit bound.
        cols = [(j,i) for j,u in enumerate(P) for i in minima(u)]
        cols += [(-1,i) for i in minima(S)]
        ids = [i for j,i in cols]
        x = (ct.c_double*len(ids))()
        w = (ct.c_double*len(budget))()
        ints = ct.c_int*len(ids)
        val = solve(len(budget), len(ids), n, ints(*(j for j,i in cols)),
                    ptr, ints(*ids), x, w)
        if val < 0:
            raise ArithmeticError("simplex failed")
        if val < r-1e-7:
            prices = [Fraction(float(y)).limit_denominator(1000000) for y in w]
            h = math.lcm(*(u.denominator for u in prices))
            return [h]+[int(u*h) for u in prices]
        active = {a:b for a,b in zip(cols,x) if b > 1e-7}
        free = [a for a in active if a[0] < 0]
        reserved = [a for a in active if a[0] >= 0]
        if wide:
            for j,u in enumerate(P):
                if not any(g==j for g,i in reserved):
                    reserved.append((j,minima(u)[0]))
        free.sort(key=lambda a:-active.get(a,0))
        reserved.sort(key=lambda a:-active.get(a,0))

    # Find a fitting tuple using few free copies, preferring high LP mass.
    choice = None
    for t in range(max(0,r-1-n),r):
        for J in combinations(reserved,r-1-t):
            if len({j for j,i in J}) != len(J):
                continue
            for W in combinations_with_replacement(free,t):
                if completions(tuple(sorted(i for j,i in J+W))):
                    choice = J+W
                    break
            if choice:
                break
        if choice:
            break
    if not choice:
        raise RuntimeError("no split found by the heuristic")
    slack = list(budget)
    for j,i in choice:
        slack = [b-a for b,a in zip(slack,profiles[i])]
    for j,i in choice:
        if j < 0:
            continue
        remaining = [b-a+c for b,a,c in zip(slack,profiles[bounds[j]],profiles[i])]
        if min(remaining) >= 0:
            slack = remaining
        else:
            # The representative fits, but its domain is too wide.
            u = cap([a+b for a,b in zip(profiles[i],slack)])
            hit = P[j] & boxes[u]
            return [j,u,search(S,P[:j]+(hit,)+P[j+1:]),
                    search(S,P[:j]+(P[j]^hit,)+P[j+1:])]
    assert t
    # Divide remaining slack among the free profiles. Either box heuristic
    # gives a logically exhaustive branch, regardless of the LP solution.
    candidates = (cap([a+b//t for a,b in zip(profiles[i],slack)])
                  for j,i in choice if j == -1)
    u = (max if wide else min)(candidates, key=lambda i:(S & boxes[i]).bit_count())
    hit = S & boxes[u]
    return [-1,u,search(S,P+(hit,)),search(S^hit,P)]

tree = search(full)
with open(f'new-{L}-{r}.json','w') as f:
    f.write(json.dumps(tree,separators=(',',':')))
print('Finished',calls,'search calls')
