from fractions import Fraction as F
from itertools import combinations
from math import comb, gcd, log2, prod
from functools import reduce

# The list of alphabet measures is ordered by increasing input degree.
# Gamma is the density-loss power of the last auxiliary set.
parameters = {
    5: ([F(2,3), F(1,4)], F(1)),
    6: ([F(2,3), F(1,4)], F(1)),
    7: ([F(3,4), F(23,90)], F(2,3)),
    8: ([F(3,4), F(1,3)], F(1,2)),
    9: ([F(3,4), F(583,1728), F(1,16)], F(1)),
    10: ([F(4,5), F(49,144), F(84911,1344000)], F(1)),
    11: ([F(4,5), F(295,864), F(2857,43200)], F(4,5)),
    12: ([F(4,5), F(647,1890), F(105409,1512000)], F(4,5)),
    13: ([F(49,60), F(437,1260), F(123,1760)], F(2,3)),
    14: ([F(5,6), F(3,8), F(1,10)], F(2,3)),
    15: ([F(17,20), F(3,8), F(1,10)], F(4,7)),
    16: ([F(17,20), F(3,8), F(1,10)], F(1,2)),
}

def primitive(column):
    first = next(v for v in column if v)
    g = reduce(gcd, column)
    return tuple(x//g if first>0 else -x//g for x in column)


def rank_test():
    # For D=8 the columns are the ninth differences of the
    # indicator of each four-element block.
    columns=set()
    for block in combinations(range(15),4):
        col=tuple(sum((-1)**(9-j)*comb(9,j) for j in range(10)
                      if i+j in block) for i in range(6))
        assert any(col)
        columns.add(primitive(col))
    assert len(columns)==1365
    print(len(columns),"distinct primitive columns for length 15.")
    for k,D in [(7,4),(11,8),(13,8),(15,8)]:
        kappa=parameters[k][1]
        unexpected=[]
        for t in range(1,k-D):
            b=(k-D+t)//(t+1)
            for r in range(t+2,min(k,t+1+D//b)+1):
                if F(r-t-1,r-1)>kappa:
                    unexpected.append((t,r))
        assert unexpected==([(1,4)] if k==15 else [])
        print(f"k={k}, D={D}, gamma={kappa}, exceptional (rank, blocks)={unexpected}")


def coefficients():
    print(" k  alphabets   gamma   binary coefficient")
    for k,(dens,gamma) in parameters.items():
        n=len(dens)+1
        assert 2**(n-1)<k<=2**n
        cost=prod(log2(1/x) for x in dens)
        coeff=n*(2**(n-1)*gamma*cost)**(1/n)
        print(f"{k:>2}  "+" ".join(map(str,dens))+f"   {gamma}    {coeff:.10f}")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions by omitting -O.")
    rank_test()
    coefficients()
    print("PASS")
