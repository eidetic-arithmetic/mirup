"""Arithmetic checks for gap_two.md. Run with Python 3.8+ without -O."""
from math import comb
from collections import Counter

def patterns(total, minimum=1):
    if total == 0:
        yield ()
    for w in (1, 2, 3, 4, 5, 6, 8):
        if minimum <= w <= total:
            for tail in patterns(total-w, w):
                yield (w,) + tail

def check_bins():
    # At weight 15 the signed coordinate contribution has magnitude < 0.15.
    offset = lambda row: len(row) - 3 * row.count(8)
    rows = list(patterns(15))
    assert all(offset(row) >= 0 for row in rows)
    assert {row for row in rows if offset(row) == 0} == {
        (1,6,8), (2,5,8), (3,4,8)}
    extra = [(8,6), (8,5,1), (8,4,2)] * 5 + [(3,3,3), (3,3)]
    assert all(sum(row) <= 14 for row in extra)
    assert Counter(w for row in extra for w in row) == Counter(
        [8]*15 + list(range(1,7))*5)
    assert len(extra) - 15 == 2

def differences(y):
    result = []
    while y:
        result.append(y[0])
        y = [b-a for a,b in zip(y,y[1:])]
    return result

def evaluate(coefs, x):
    return sum(c * comb(x, i) for i,c in enumerate(coefs))

def children(p, z, C):
    charge = 0
    for i in range(6*C):
        residue = (z+i) % 6
        charge += int((z+p+i) % 6 == 0)
        yield residue, C+charge
        exit_bound = 4-p+(residue+p+6)//6
        assert exit_bound >= 0
        charge += exit_bound

def count(local):
    # Newton coefficients for each residue at depth six.
    table = [differences([local(0),local(1)]) for _ in range(6)]
    for p in reversed(range(6)):
        degree = 7-p
        def value(z,C):
            return local(C)+sum(evaluate(table[r],x)
                                for r,x in children(p,z,C))
        nxt = []
        for z in range(6):
            coefs = differences([value(z,C) for C in range(degree+4)])
            assert coefs[degree+1:] == [0]*3
            nxt.append(coefs[:degree+1])
        table = nxt
    return sum(evaluate(table[0],C) for C in (5,10,15))

if __name__ == '__main__':
    check_bins()
    K = count(lambda C:C)
    N = count(lambda C:1)
    d = count(lambda C:2*C+1)
    assert d == 2*K+N == 86226300654171344877773247678031404003
    assert K == 43113149994331200873106222680870246210
    print(f'{K=:,}\n{N=:,}\n{d=:,}')
