#!/usr/bin/env python3
"""Exact checks for Mixed moments and three-term progressions.

Requires Python 3.9 or later. This checks rational parameters, the
piecewise affine estimates and the interval costs. The analytic
estimates used to obtain the gains are proved in the paper.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
import sys

if sys.flags.optimize:
    raise SystemExit("Run without -O. The checks use assertions.")

A, t, s = map(Q, ("1.7125", "1.0000001", ".57509"))
nu, cap, sigma = map(Q, (".1437501", ".1437502", ".5000001"))
Bmin, epsJ = Q("2.4249998"), Q(".30")
a, P = A/3, 3*A/2
Xi, H, Ht = A+s, A+s/2, A+a/2
m, c, w, r = map(Q, (".36370", ".56086", ".06073", ".01471"))
margin = Q(1, 100000)

# M. We use w2 for the second chord weight within this experiment.
lm, w2, u, x2, l2 = map(Q, (".42814", ".188", ".17935", ".64376", ".999999"))
x1 = (1-w2)*s/(1-u-w2*s/x2)
z = l2*s/x2
L = 2*u+(1-w2)*lm+w2*z
G = 3*u+2*w2*z
am = L-u

# C
flag = Q("2.2875")
lc = 2*s/P
tc = lc**2/((Q(35, 8)+lc)*(2-lc))
ac = lc-(2-lc)*tc

# W
lw, uw, rho = map(Q, (".29778", ".1865", ".10799"))
xw = s/(1-uw)
Lw, Gw = lw+2*uw, 3*uw
tw = rho/(1-rho)
aw = (Lw-uw-4*rho/3)/(1-rho)
Bc, Bt = 3*(H+s/(2*rho))/2, t+3*Ht


def pos(x):
    return max(x, Q(0))


def display(x):
    """Truncate to 12 decimal places for display only."""
    n = abs(x.numerator)*10**12 // x.denominator
    return ("-" if x < 0 else "") + f"{n//10**12}.{n%10**12:012d}"


def parameters():
    assert m+c+w+r == 1 and min(m, c, w, r) > 0
    assert 1 < t < A < 2 and 3-t < 2 and 2 < Bmin < 2*A-t
    assert 0 < nu < cap < (Bmin-t)/2 and Q(1, 2) < sigma < Q(2, 3)
    assert 2*nu < epsJ < Bmin-t and 0 < a < s
    eps = Q(1, 10**11)
    eta, rank, outer, B0 = 4*eps, A-20*eps, A-10*eps, Bmin+eps
    assert 0 < eps < eta/2 and t < Q("1.64") < rank < outer < A
    assert Bmin < B0 < 2*outer-t and A-rank+3*eps < cap-nu
    assert (B0-t)/2 > nu+10*eps and max(x1, x2, xw, s)+nu+3*eps < rank
    for scale in (s, a):
        xi = A+scale-2*eta
        h = xi-scale/2
        assert nu < scale/2 and scale+nu < 1
        assert (A+scale)/2+nu < Q("1.5") < A
        assert xi > t+2*epsJ+eps+nu and xi > Q("2.14")
        assert xi-h/Q("1.99") > h/2+nu
    assert 0 < w2 < 1 and 0 < u < 1 and 1-u == (1-w2)*s/x1+w2*s/x2
    assert s < min(x1, x2, xw) <= max(x1, x2, xw) < 1-nu
    assert 0 < lm < lm*x1/s < 1 and 0 < l2 < min(1, Bmin/t)
    assert 2*x2-l2*t > 2*nu
    assert Q(".8739") < G < Q(".874") < L < Q(".8743")
    assert 0 < 1-L+G < 1
    assert Q(1, 4) < lc < Q(5, 8) and 0 < flag < Xi-2*eta < Xi < 4*s
    assert 0 < lw < lw*xw/s < 1 and 0 < Gw < Lw < 1
    assert Lw == Q(".67078") and Gw == Q(".5595") and Lw-Gw == Q(".11128")
    assert 0 < rho < rho+(1-rho)/300 < Q(1, 9) < Lw-Gw
    assert min(am, ac, aw, tc, tw) > 0
    assert Q("1.3")+nu+Q(".1") < Q("1.64")
    assert Q("2.02") < Q("2.05") < Q("2.09") < Q("2.14") < A+a
    print("Packing, scales, columns and mixed interpolation passed.")
    print("Inverse half-orders", *(display(x) for x in
                                  (rho+(1-rho)/300, Q(1, 9), Lw-Gw)))


def high():
    # H_T >= Ht - D/2 + (B-Bt)_+/3, using P = Ht+a.
    assert Ht+a == P and Bt == Q("6.9937501") < Bc
    y = m*(1-L)-w*Lw/(1-rho)
    f = r/3-2*w*tw/3
    cover = m*L+c*ac+w*aw-r/2
    credit = c*(1+tc)*(1-lc)*flag-m*H
    excess = (1-r)*H+r*Ht-2*t
    assert y > Q(".0000505") and f > Q(".0000018")
    assert cover > Q(".56") and credit > Q(".000066")
    assert excess > Q(".00001349") > margin
    print("High y, f, cover, flag, excess", *(display(x) for x in
                                            (y, f, cover, credit, excess)))
    print("Breakpoints Bt and Bc", display(Bt), display(Bc))


def cap_at(B):
    return cap+sigma*(B-Bmin)


def low(B, g):
    D = pos(3*A+3*g-2*B)
    mc = B-s-(1-u)*g-(1-w2)*pos(lm*B-2*s)+am*D
    bc = s+g+pos(lc*B-2*s)
    cc = B-bc+tc*(B/3-bc)+ac*D
    bw = s+(1-uw)*g+pos(lw*B-2*s)
    wc = B-bw+tw*(B/3-bw)+aw*D
    return m*mc+c*cc+w*wc+r*min(Ht, B-a-g)-2*t


def envelope(B):
    return low(B, min(cap_at(B), pos(2*B/3-A)))


def vertices():
    # Boundaries and hinges, each represented by u B + v g = h.
    lines = [(1, 0, Bmin), (0, 1, 0), (-sigma, 1, cap-sigma*Bmin),
             (2, -3, 3*A), (1, -1, P), (lm, 0, 2*s),
             (lc, 0, 2*s), (lw, 0, 2*s)]
    points = set()
    for (u1, v1, h1), (u2, v2, h2) in combinations(lines, 2):
        det = u1*v2-u2*v1
        if det:
            B = Q(h1*v2-h2*v1, det)
            g = Q(u1*h2-u2*h1, det)
            if B >= Bmin and 0 <= g <= cap_at(B):
                points.add((B, g))
    return points


def low_certificate():
    neg = -m*(1-u)-c*(1+tc)-w*(1+tw)*(1-uw)
    plus = neg-r+3*(m*am+c*ac+w*aw)
    assert neg < 0 < Q(".56") < plus
    E = (A+cap-sigma*Bmin)/(Q(2, 3)-sigma)
    knots = [Bmin, P, 2*s/lm, E, 2*s/lw]
    assert all(x < y for x, y in zip(knots, knots[1:]))
    floors = [14219, 12754, 13557163, 183148, 185056]
    print("Low knot and excess")
    for B, n in zip(knots, floors):
        assert envelope(B) > Q(n, 10**9) > margin
        print(display(B), display(envelope(B)))
    # In the recession cone g/B ranges from 0 to sigma < 2/3.
    def slope(q):
        return (m*(1-(1-u)*q-(1-w2)*lm)
                + c*(1+tc/3-(1+tc)*(q+lc))
                + w*(1+tw/3-(1+tw)*((1-uw)*q+lw)))
    assert min(slope(Q(0)), slope(sigma)) > Q(".12331")
    assert envelope(knots[-1]+1)-envelope(knots[-1]) == slope(sigma)
    points = vertices()
    assert len(points) == 12
    assert min(low(B, g) for B, g in points) == envelope(P) == low(P, Q(0))
    assert all(low(B, g) >= envelope(B) for B, g in points)
    print("Extreme recession slopes", display(slope(Q(0))), display(slope(sigma)))
    print("All 12 vertices passed. Minimum low excess", envelope(P))


def coefficients():
    # Terms multiply B, -s, -g, D, -(lm B-2s)_+, -(B-P)_+,
    # -(lw B-2s)_+, Ht and -(P+g-B)_+, respectively.
    coeff = (m+c*(1+tc/3)+w*(1+tw/3), m+c*(1+tc)+w*(1+tw),
             m*(1-u)+c*(1+tc)+w*(1+tw)*(1-uw), m*am+c*ac+w*aw,
             m*(1-w2), c*(1+tc)*lc, w*(1+tw), r, r)
    den = lcm(*(x.denominator for x in coeff))
    nums = [int(x*den) for x in coeff]
    for B, g in vertices():
        values = (B, -s, -g, pos(3*A+3*g-2*B), -pos(lm*B-2*s),
                  -pos(B-P), -pos(lw*B-2*s), Ht, -pos(P+g-B))
        assert sum(q*x for q, x in zip(nums, values))/den == low(B, g)+2*t
    print("Low common denominator", den)
    print("Low numerators", *nums)


def interval():
    R0, R, lo, hi = map(Q, ("1.2", "1.7", "1.6", "1.61"))
    assert 1-A/2 < nu < Q(1, 2) and 1 < R0 < R < A and R+nu < 2
    eta = 1-1/t
    c0, c1 = 2+eta/8, 64/eta
    assert eta == Q(1, 10000001) and 2 < c0 < 3 < c1
    assert 1+eta/4 < t < R and 3-(1+eta/4)/t > 2+3*eta/4
    assert 3*(1-c0/c1) > c0 and 1-c0/c1 > 1-3*eta/64
    assert (2+3*eta/4)*(1-3*eta/64)-c0 == eta*(136-9*eta)/256 > 0
    v, dr, d, eps = Q(1), Q(".15"), Q("1.3"), Q(".01")
    assert v+2*nu < lo < hi < R and 0 < eps < dr and nu < dr
    assert v+dr < lo-2*nu and v+dr < d < lo-nu
    assert v+3*dr+3*eps == Q("1.48") < R and 2+A+Q(1, 4) < 6
    limit = 1/(2+A)
    assert limit == Q(80, 297) > Q(20000, 74257)
    print("Interval transfer passed. Strict limiting threshold", limit)
    print("Difference from the previous threshold", limit-Q(20000, 74257))


def controls():
    # Each change invalidates a specific step of this certificate.
    assert c*(1-lc)*flag < m*H                     # round away the flag multiplier
    assert r/4 < 2*w*tw/3                          # lower the tail coefficient
    assert rho+(1-rho)/200 > Q(1, 9)               # use moment 400 here
    assert low(P, Q(0)) < Q(".000013")              # demand a larger margin
    print("Four negative controls passed.")


if __name__ == "__main__":
    parameters()
    high()
    low_certificate()
    coefficients()
    interval()
    controls()
