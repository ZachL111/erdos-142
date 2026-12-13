"""Exact quartic lift certificates for the periodic-lifts paper. Python 3.9+."""
from fractions import Fraction as F
from itertools import combinations
from math import comb, prod, lcm


def words(k):
    # All possible labels at even positions in a row with high even entries.
    ix = list(range(0,k,2))
    # v interpolates 1,0,1,0,1 in its first five slots.
    v = [1,-1,2,-4,8]
    vals = [sum(comb(i,j)*a for j,a in enumerate(v)) for i in ix]
    assert all((x-1)%16 == 0 for x in vals)
    W = {tuple(((x-1)//16)%8 for x in vals)}
    for j in range(5):
        c = [comb(i,j) for i in ix]
        W = {tuple((x+a*y)%8 for x,y in zip(w,c)) for w in W for a in range(8)}
    return W


def tests(k):
    # Use the upper or lower bound according to the coefficient sign.
    # At even positions z is in [-5/3, cap), at odd in [0, 8/3).
    result=set()
    for nodes in combinations(range(k),6):
        den = [abs(prod(x-y for y in nodes if x!=y)) for x in nodes]
        scale = 3*lcm(*den)
        for sign in [-1,1]:
            w = [0]*k
            for j,i in enumerate(nodes):
                w[i] = sign*(-1)**j*(scale//den[j])
            high = tuple(max(0,x) for x in w[0::2])
            if not any(high):
                continue
            charge = (8*sum(max(0,x) for x in w[1::2])
                      + 5*sum(max(0,-x) for x in w[0::2]))//3
            result.add((charge,high))
    return result


def verify(k,caps):
    alphabet = [F(1,16)+F(3,80)*a for a in caps]
    assert 0 < min(alphabet) and max(alphabet) <= F(1,10)
    scale = lcm(*(a.denominator for a in caps))
    s = [int(scale*a) for a in caps]
    T, W = tests(k), words(k)
    for w in W:
        if not any(cost*scale + sum(c*s[j] for c,j in zip(row,w))<=0
                   for cost,row in T):
            raise ValueError((k,w))
    print(f"k={k}, words={len(W)}, tests={len(T)}, density={sum(alphabet)/8}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Omit -O to enable assertions")
    a,b,c=F(-91,405), F(-1,175), F(-7,33)
    e = F(-5,48)
    verify(10,[1,e,F(-10,63),e,F(-7,25),e,0,e])
    verify(11,[1,0,0,0,a,0,0,0])
    verify(12,[1,0,1,b,a,0,a,b])
    verify(13,[1,0,1,0,c,0,c,0])
    print("PASS")
