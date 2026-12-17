#!/usr/bin/env python3
"""Rational checks for Predictable columns and three-term progressions.

Run with Python 3.9 or later. This checks the scalar inequalities and
parameters of the analytic argument. The sampling, entropy and
operator estimates and the passage to the interval use written proofs.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import lcm
import sys

if sys.flags.optimize:
    raise SystemExit("Run without -O, since the checks use assertions.")

A = Q("1.71285")
s = Q(".57433")
t = Q("1.000001")
nu = Q(".1435755")
nu_cap = Q(".1435765")
sigma = Q(".500001")
B_min = Q("2.425698")
eps_J = Q(".30")
weight = Q(".674")
margin = Q(".00001")
pivot = 3*A/2
lam = 2*s/pivot
xi = A+s
high = A+s/2
theta = lam**2 / ((Q(35, 8)+lam)*(2-lam))
coverage = lam-(2-lam)*theta
b = Q("2.97")
K = Q(".70535")
w2 = Q(".084")
w1 = 1-w2
x2 = Q(".856")
lam2 = Q(".999")
x1 = w1*s/(K-w2*s/x2)
u = 2*s/b
z = lam2*s/x2
Lambda = 2*(1-K)+w1*u+w2*z
Gamma = 3*(1-K)+2*w2*z
alpha = Lambda+K-1
ell = 1-Lambda+Gamma


def pos(x):
    return max(x, Q(0))


def decimal(x, places=11):
    """Truncate to a fixed number of decimal places for display only."""
    a, r = divmod(abs(x.numerator)*10**places // x.denominator, 10**places)
    return ("-" if x < 0 else "") + f"{a}.{r:0{places}d}"


def parameters():
    assert 1 < t < A < 2 and 3-t < 2
    assert 2 < B_min < 2*A-t
    assert 0 < nu < nu_cap < (B_min-t)/2 and nu == 1-A/2+Q(1, 2000000)
    assert Q(1, 2) < sigma < Q(2, 3)
    assert s > 0 and s+nu < 1 and nu < s/2
    assert xi/2+nu < Q("1.5") < A
    assert 2*nu < eps_J < B_min-t and t+2*eps_J+nu < xi
    assert s < x1 < x2 < 1-nu
    assert 0 < u < 2*x1/b < 1
    assert 0 < lam2 < min(1, B_min/t)
    assert 2*x2-lam2*t-2*nu > 0
    assert 0 < w1 < 1 and 0 < w2 < 1 and w1+w2 == 1
    assert 0 < K == w1*s/x1+w2*s/x2 < 1
    assert 0 < Gamma < Lambda < 1 and alpha > 0 and ell > 0
    assert Q(".99986") < Lambda < Q(".99988")
    assert Q(".99655") < Gamma < Q(".99656")
    assert xi < 4*s and Q(1, 4) < lam < Q(1, 2)
    assert coverage == Q(35, 8)*lam/(Q(35, 8)+lam) > 0
    assert (1+theta)*(1-lam)+2*theta/3 > 0
    assert 0 < weight < 1
    # Witness for the open choices. Smaller perturbations are allowed.
    e = Q(1, 10**11)
    r, R, b0 = A-2*e, A-e, B_min+e
    assert t < r < R < A and B_min < b0 < 2*R-t
    assert x2+nu+e < r-2*e and (b0-t)/2 > nu+10*e
    assert A-r+3*e < nu_cap-nu and t+2*eps_J+nu < xi-6*e
    print("Packing and both experiments passed")
    print("lambda", lam, "theta", theta, "coverage", coverage)
    print("x1", x1, "Lambda", decimal(Lambda), "Gamma", decimal(Gamma))
    print("alpha", decimal(alpha), "ell", decimal(ell))


def columns():
    assert xi-2-nu == Q(".1436045") > 0
    # The threshold is chosen below the list exponent by more than nu.
    # Each counted slot contributes 2 before low-moment interpolation.
    assert 2*(1-lam) > 1
    # The increment appears in all three terms of the matrix split.
    assert 2*(1-lam)*(1+theta) > 1
    rank = lam/(Q(7, 8)+lam/5)
    assert lam*rank/5 == lam-7*rank/8 == theta*(2-lam)
    print("Counting slack", xi-2-nu, "gain per flag", decimal(2*(1-lam)*(1+theta)))


def low_gap(B, g, compress=True):
    D = pos(3*A+3*g-2*B)
    charge = s+g+pos(lam*B-2*s)
    price = B-charge+coverage*D
    if compress:
        price += theta*(B/3-charge)
    ms = B-s-K*g-w1*pos(u*B-2*s)+alpha*D
    return weight*price+(1-weight)*ms-2*t


def vertices():
    # Affine lines a*B + b'*g = c, covering all hinges and domain edges.
    lines = [(1, 0, B_min), (1, 0, pivot), (1, 0, b),
             (0, 1, Q(0)), (-sigma, 1, nu_cap-sigma*B_min), (-2, 3, -3*A)]
    result = set()
    for (a, v, c), (d, e, f) in combinations(lines, 2):
        det = Q(a*e-v*d)
        if not det:
            continue
        B, g = (c*e-v*f)/det, (a*f-d*c)/det
        if B >= B_min and 0 <= g <= nu_cap+sigma*(B-B_min):
            result.add((B, g))
    return sorted(result)


def certificate():
    assert xi > 2 and 1-Lambda > 0
    for label, h in [("Unflagged", high), ("Flagged", weight*(high+1))]:
        print(label, "high lower bound minus 2t", decimal(h-2*t))
        assert h-2*t > margin
    assert high-2*t == Q(13, 1000000)
    print("Low vertices and excess over 2t, decimals truncated")
    pts = vertices()
    bounds = [".00010", ".084", ".000017", ".126",
              ".279", ".032", ".12", ".003"]
    assert len(pts) == len(bounds) == 8
    for (B, g), lower in zip(pts, bounds):
        gap = low_gap(B, g)
        assert gap > Q(lower)
        print(decimal(B), decimal(g), decimal(gap))
    low_min = min(low_gap(*pt) for pt in pts)
    assert low_min == low_gap(pivot, 0) > margin
    print("Exact low minimum excess", low_min)
    # The wedge beyond the final intersection has only two extreme rays.
    B, g = pts[-1]
    assert B == (A+nu_cap-sigma*B_min)/(Q(2, 3)-sigma)
    assert Q("3.8614") < B < Q("3.8615") and B > b > pivot
    for m in (Q(0), sigma):
        slope = (weight*(1-lam-m+theta*(Q(1, 3)-lam-m))
                 +(1-weight)*(1-K*m-w1*u))
        assert low_gap(B+1, g+m)-low_gap(B, g) == slope
        assert slope > (Q(".58") if m == 0 else Q(".118"))
        print("Low slope", m, decimal(slope))
    # Without the flag improvement the exact high cost fails at the cutoff.
    d = xi+high/ell
    assert weight*high+(1-weight)*(1-Lambda)*d < 2*t
    # Dropping the compression bonus fails at the critical low vertex.
    assert low_gap(pivot, 0, False) < 0
    # The smaller flag lower bound alone would miss the margin at weight .6.
    assert Q(".6")*(high+1) < 2*t
    print("Uniform margin", margin, "and three negative controls passed")


def coefficient_table():
    # Coefficients in Gains.lean, with negative signs on s, g and hinges.
    coeff = (1+weight*theta/3, 1+weight*theta, weight*(1+theta)+(1-weight)*K,
             weight*coverage+(1-weight)*alpha, weight*(1+theta)*lam, (1-weight)*w1*u)
    den = lcm(*(x.denominator for x in coeff))
    nums = [int(x*den) for x in coeff]
    for B, g in vertices():
        values = [B, -s, -g, pos(3*A+3*g-2*B), -pos(B-pivot), -pos(B-b)]
        assert sum(a*x for a, x in zip(nums, values))/den == low_gap(B, g)+2*t
    print("Low common denominator", den)
    print("Low numerators", *nums)


def interval():
    R0, R, a, b = map(Q, ("1.2", "1.7", "1.6", "1.61"))
    assert 1-A/2 < nu < Q(1, 2) and 1 < R0 < R < A and R+nu < 2
    eta = 1-1/t
    c0, c1 = 2+eta/8, 64/eta
    assert 2 < c0 < 3 < c1 and 1+eta/4 < min(R, t)
    assert 3-(1+eta/4)/t >= 2+3*eta/4
    assert (2+3*eta/4)*(1-3*eta/64) > c0 and 3*(1-c0/c1) > c0
    v, delta, d, e = Q(1), Q(".15"), Q("1.3"), Q(".01")
    assert 1+2*nu < a < b < R and 0 < e < delta and nu < delta
    assert v+delta < a-2*nu and v+delta < d < a-nu
    assert v+3*delta+3*e < R
    limit = 1/(2+A)
    assert limit == Q(20000, 74257) and limit-Q(625, 2321) > 0
    print("Interval transfer passed. Strict limiting exponent", limit)
    print("Difference from 625/2321 at the limiting threshold", limit-Q(625, 2321))


if __name__ == "__main__":
    parameters()
    columns()
    certificate()
    coefficient_table()
    interval()
