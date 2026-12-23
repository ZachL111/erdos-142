"""Exact arithmetic for Period-six lifts. Python 3, standard library only."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import gcd, prod, isqrt
import sys
if not __debug__:
    raise SystemExit("Assertions are required.")

def orbit_check(cut=2, pattern=(0,3,4,3,0,7)):
    count=0
    for s in (-1,1):
        o=[s*pattern[i%6] for i in range(36)]
        for init in product(range(3),repeat=3):
            b=list(init)
            for i in range(33):
                t=o[i+3]-3*o[i+2]+3*o[i+1]-o[i]
                assert t%12==0
                b.append((b[i]-t//12)%3)
            assert all((b[j+6]-b[j]+s)%3==0 for j in range(0,30,6))
            j=next((j for j in (0,6,12) if b[j]==cut),None)
            assert j is not None and b[j+18]==cut
            nodes=(j,j+5,j+18,j+23)
            assert [o[i] for i in nodes]==[0,s*7,0,s*7]
            assert all(sum(w*i**d for w,i in zip((-13,23,-23,13),nodes))==0
                       for d in range(3))
            count+=1
    return count

def prime(q):
    return q>=2 and all(q%i for i in range(2,isqrt(q)+1))

@lru_cache(None)
def farey(r):
    return sum(gcd(i,j)==1 for j in range(1,r+1) for i in range(1,j+1))

def threshold(D,r):
    return 2*D+1+(D+1)*(farey(r)-1)

def stage(k,D):
    if D==2:return Q(139,234) if k<68 else Q(8,13)
    if D in (4,8,16):return {4:Q(1,4),8:Q(1,25),16:Q(163,820125)}[D]
    r=10 if D==1 else 1
    assert D==1 or D>=32
    while threshold(D,r+1)<=k:r+=1
    return Q(r,(r+1)*2**(D-1))

def terminal(k,D):
    if k<=64:return {62:Q(3,5),63:Q(4,7),64:Q(1,2)}[k]
    if k==2*D:return Q(1,2)
    h=k-D
    if not any(prime(q) for q in range(D+2,k+1)):return Q(1)
    vals=[]
    for t in range(1,h):
        a=D//((h+t)//(t+1))
        vals.append(Q(a,a+t))
    return max(vals)

def log_bounds(x):
    assert 1<=x<=2
    v=(x-1)/(x+1)
    lo=sum(2*v**i/i for i in range(1,52,2))
    return lo,lo+2*v**53/(53*(1-v*v))

L,H=log_bounds(Q(2))
@lru_cache(None)
def loss(r):
    assert 0<r<1
    x=1/r
    j=x.numerator.bit_length()-x.denominator.bit_length()
    if x<2**j:j-=1
    a,b=log_bounds(x/2**j)
    return j+a/H,j+b/L

@lru_cache(None)
def factors(rs):
    return tuple(prod(loss(r)[j] for r in rs) for j in (0,1))

scale=10**9
def interval(rs,g):
    n=len(rs)+1
    m=2**(n-1)*n**n*g*scale**n
    lo,hi=(m*t for t in factors(rs))
    a,b=0,scale*2**(n+4)
    while b-a>1:
        v=(a+b)//2
        if v**n<lo:a=v
        else:b=v
    assert a**n<lo<=hi<b**n
    return a,b

def compare(rs,g,ref,gr):
    a,b=interval(rs,g)
    c,d=interval(ref,gr)
    assert b<c
    return b,c

def run():
    assert orbit_check()==54
    assert Q(8,13)-Q(7,12)==Q(5,156)
    assert (2*Q(8,13)+Q(7,12)-Q(5,156))/3==Q(139,234)
    assert threshold(2,8)==68 and threshold(32,2)==98
    assert terminal(65,64)==terminal(66,64)==1
    assert terminal(67,64)==Q(32,33)
    ref=(Q(10,11),Q(6949,11700),Q(1,4),Q(1,25),Q(9781,49207500))
    failures=0
    for test in (lambda:orbit_check(3),lambda:orbit_check(pattern=(0,3,4,3,0,6)),
                 lambda:loss(Q(0)),lambda:loss(Q(1)),lambda:compare(ref,Q(1),ref,Q(1)),
                 lambda:compare(ref,Q(1),ref,Q(1,2))):
        try:test()
        except AssertionError:failures+=1
    assert failures==6
    print('54 aligned bucket words passed. Six negative controls rejected.')
    print('All coefficients scaled by 10^9. Strict bounds.')
    if '--all' in sys.argv:print('k n gamma upper reference_lower densities')
    for k in range(62,1025):
        n=(k-1).bit_length()
        D=2**(n-1)
        rs=tuple(stage(k,2**j) for j in range(n-1))
        g=terminal(k,D)
        baseline=ref+tuple(Q(1,2**(2**j)) for j in range(5,n-1))
        gr=g if k<=64 or k==2*D else Q(1)
        b,c=compare(rs,g,baseline,gr)
        if '--all' in sys.argv or k in (62,63,64,65,66,67,68,127,128,129,256,257,512,513,1024):
            print(k,n,g,b,c,*(rs if '--all' in sys.argv else ()))
    print('963 strictly smaller coefficients than the stated reference family.')
if __name__=='__main__':run()
