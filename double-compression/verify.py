#!/usr/bin/env python3
"""Exact checks for Double compression and three-term arithmetic progressions.

Run with Python 3.9 or later. Only standard library modules are used.
This checks the scalar certificate, finite examples of the sampling
identity, and the parameters of the interval deduction. It does not
verify the analytic estimates, limit arguments or the entire theorem.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from typing import NamedTuple
import sys

if sys.flags.optimize:
    raise SystemExit("Run without -O, since the checks use assertions.")

A = Q("1.7138")
s = Q(".57246")
t = Q("1.000001")
nu = Q(".1431005")
nu_cap = Q(".1431015")
sigma = Q(".500001")
B_min = Q("2.427598")
eps_J = Q(".30")
x1, x2, lam2 = Q(".70"), Q(".572461"), Q(".858")
weight = (Q(".55"), Q(".08"), Q(".37"))
pivot = 3*A/2
lam = 2*s/pivot
xi = A+s
high = A+s/2
theta = lam**2 / ((7+lam)*(2-lam))
coverage = 7*lam/(7+lam)
margin = Q(".00002")


def pos(x):
    return max(x, Q(0))


def decimal(x, places=10):
    """Truncate to a fixed number of decimal places for display only."""
    units, decimal_part = divmod(abs(x.numerator)*10**places // x.denominator,
                                 10**places)
    return ("-" if x < 0 else "") + f"{units}.{decimal_part:0{places}d}"


class Atom(NamedTuple):
    pivot: Q
    w: Q
    K: Q
    Lambda: Q
    Gamma: Q
    ell: Q
    alpha: Q


def make_atom(b, w):
    assert 0 <= w <= 1 and 0 < 2*s/b < 2*x1/b <= 1
    K = 1-w+w*s/x2
    upper = 2*(1-K)+(1-w)*(2*s/b)+w*s*lam2/x2
    charge = 3*(1-K)+2*w*s*lam2/x2
    ell = 1-upper+charge
    alpha = upper+K-1
    assert 0 <= charge <= upper <= 1 and ell > 0 and alpha > 0
    return Atom(b, w, K, upper, charge, ell, alpha)


atoms = (make_atom(pivot, Q(".341")), make_atom(Q("3.8"), Q(0)))


def geometry():
    assert sum(weight) == 1 and min(weight) > 0
    assert 1 < t < A < 2 and 3-t < 2
    assert 2 < B_min < 2*A-t
    assert 0 < nu < nu_cap < (B_min-t)/2
    assert Q(1, 2) < sigma < Q(2, 3)
    assert 0 < s and s+nu < 1 and nu < s/2 and xi/2+nu < A
    assert 2*nu < eps_J < B_min-t and t+2*eps_J+nu < xi
    assert s < min(x1, x2) <= max(x1, x2) < 1-nu
    assert 0 < lam2 < min(1, B_min/t)
    assert 2*x2-lam2*t-2*nu == Q(".000720142") > 0
    assert xi/2+nu < Q("1.5") < A
    assert 8*s >= 2*xi and 0 < lam < 1
    assert Q(".58607") < atoms[0].Lambda < Q(".58609")
    assert Q(".58515") < atoms[0].Gamma < Q(".58517")
    assert Q(".58607") < atoms[0].alpha < Q(".58609")
    # Witness for the strict packing inequalities before taking limits.
    e = Q(1, 10**11)
    r, R, b0 = A-2*e, A-e, B_min+e
    assert t < r < R < A and B_min < b0 < 2*R-t
    assert max(x1, x2, s)+e < r-2*e
    assert (b0-t)/2 > nu+10*e and A-r+3*e < nu_cap-nu
    assert t+2*eps_J+nu+e < xi-6*e
    # Gains per unit alpha, the interpolation weight and coverage.
    rank = 8*lam/(7+lam)
    assert lam*rank/8 == lam-7*rank/8 == theta*(2-lam)
    assert coverage == lam-(2-lam)*theta > 0
    assert (1+theta)*(1-lam)+2*theta/3 > 0
    print("Packing, moments, clipping and compression algebra passed")
    print("lambda", lam, "theta", theta, "coverage", coverage)


def mean(values):
    assert len(values) == len(weight)
    return sum(w*x for w, x in zip(weight, values))


def high_gap(d):
    scores = [(1-a.Lambda)*d+pos(high-a.ell*pos(d-xi)) for a in atoms]
    return mean(scores+[high])-2*t


def low_gap(B, g, use_compression=True):
    D = pos(3*A+3*g-2*B)
    scores = [B-s-a.K*g-(1-a.w)*pos(2*s*B/a.pivot-2*s)+a.alpha*D
              for a in atoms]
    charge = s+g+pos(lam*B-2*s)
    third = B-charge+coverage*D
    if use_compression:
        third += theta*(B/3-charge)
    return mean(scores+[third])-2*t


def vertices():
    # Lines specified by a B + b g = c.
    lines = [(1, 0, B_min), (1, 0, pivot), (1, 0, Q("3.8")),
             (0, 1, Q(0)), (-sigma, 1, nu_cap-sigma*B_min), (-2, 3, -3*A)]
    result = set()
    for (a, b, c), (d, e, f) in combinations(lines, 2):
        det = Q(a*e-b*d)
        if not det:
            continue
        B, g = (c*e-b*f)/det, (a*f-d*c)/det
        if B >= B_min and 0 <= g <= nu_cap+sigma*(B-B_min):
            result.add((B, g))
    return sorted(result)


def scalar_certificate():
    print("High breakpoints and excess over 2t, decimals truncated")
    cuts = sorted({Q(0), xi, *(xi+high/a.ell for a in atoms)})
    assert len(cuts) == 4
    for d in cuts:
        print(decimal(d), decimal(high_gap(d)))
    assert mean([1-a.Lambda for a in atoms]+[0]) > 0
    high_min = min(map(high_gap, cuts))
    assert high_min == high_gap(Q(0)) == Q(7, 250000) > margin

    print("Low vertices and excess over 2t, decimals truncated")
    pts = vertices()
    bounds = [".00013", ".071", ".0000415", ".106",
              ".82", ".0027", ".0075", ".0014"]
    assert len(pts) == len(bounds) == 8
    for (B, g), lower in zip(pts, bounds):
        gap = low_gap(B, g)
        assert gap > Q(lower)
        print(decimal(B), decimal(g), decimal(gap))
    low_min = min(low_gap(*pt) for pt in pts)
    assert low_min == low_gap(pivot, Q(0)) == Q(78817471721, 1897120730000000)
    assert low_min > margin
    Bc = (A+nu_cap-sigma*B_min)/(Q(2, 3)-sigma)
    assert Q("3.8586") < Bc == max(b for b, _ in pts) < Q("3.8587")
    assert Bc > max(a.pivot for a in atoms)
    for m, lower in [(Q(0), Q(".648")), (sigma, Q(".145"))]:
        assert 3*m < 2
        slopes = [1-a.K*m-(1-a.w)*2*s/a.pivot for a in atoms]
        slopes.append(1-m-lam+theta*(Q(1, 3)-m-lam))
        slope = mean(slopes)
        assert slope > lower
        g0 = nu_cap+sigma*(Bc-B_min)
        assert low_gap(Bc+1, g0+m)-low_gap(Bc, g0) == slope
        print("Low slope at", m, decimal(slope))
    print("Exact minima", high_min, low_min)
    # Without the extra low return the critical vertex fails.
    assert low_gap(pivot, Q(0), False) < 0
    assert high_min < Q(".00003")
    print("Uniform margin", margin, "and two negative controls passed")


def sampling_example():
    """Enumerate two adaptive lists with hidden ranks and null draws."""
    sizes, length = (3, 4), 2
    rows = list(product(*(range(b) for b in sizes)))

    def allowed(prefix):
        i, j = divmod(len(prefix), length)
        # A deterministic rule depending on earlier draws. The second
        # position can stop even if the first was successful.
        stop = j == 1 and prefix[-1] == i
        if stop:
            return ()
        code = sum((q+2)*(v+1) for q, v in enumerate(prefix))
        return tuple(v for v in range(sizes[i])
                     if (v+code+i) % 5 != 1 and (j == 0 or v != prefix[-1]))

    def enumerate_paths(row=None, ranks=(), prefix=(), failures=(), mass=Q(1)):
        if len(prefix) == length*len(sizes):
            yield prefix, failures, mass
            return
        i, j = divmod(len(prefix), length)
        choices = allowed(prefix)
        if row is not None and j == ranks[i]:
            if row[i] in choices:
                choices = (row[i],)
            else:
                failures += (i,)
        choices = choices or (-1,)
        for v in choices:
            yield from enumerate_paths(row, ranks, prefix+(v,), failures,
                                       mass/len(choices))

    blank = list(enumerate_paths())
    assert sum(m for _, _, m in blank) == 1
    comparisons = 0
    for row in rows:
        truth = defaultdict(Q)
        for ranks in product(range(length), repeat=len(sizes)):
            for _, failures, mass in enumerate_paths(row, ranks):
                truth[failures] += mass/length**len(sizes)
        assert sum(truth.values()) == 1
        for mask in range(4):
            failures = tuple(i for i in range(2) if mask & (1 << i))
            kept = tuple(i for i in range(2) if i not in failures)
            Z = 1
            for i in failures:
                Z *= sizes[i]
            N = length**len(kept)
            first, second = Q(0), Q(0)
            for path, _, mass in blank:
                for ranks in product(range(length), repeat=len(kept)):
                    chosen = [length*i+j for i, j in zip(kept, ranks)]
                    if any(path[q] != row[i] for i, q in zip(kept, chosen)):
                        continue
                    a = Q(1)
                    for i, q in zip(kept, chosen):
                        a *= Q(len(allowed(path[:q])), sizes[i])
                    for i in failures:
                        a *= Q(sum(row[i] not in allowed(path[:length*i+j])
                                   for j in range(length)), length)
                    first += mass*a*len(rows)/(N*Z)
                    second += mass*a*a*len(rows)/(N*Z)
            assert 0 <= second <= first == truth[failures] <= 1
            comparisons += 1
    assert comparisons == 48
    print("Adaptive sampling identity and square domination passed",
          comparisons, "row and failure cases")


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
    assert limit == Q(5000, 18569) and limit-Q(7, 26) == Q(17, 482794)
    print("Interval transfer passed. Strict limiting exponent", limit)
    print("Difference from 7/26 at the limiting threshold", limit-Q(7, 26))


if __name__ == "__main__":
    geometry()
    scalar_certificate()
    sampling_example()
    interval()
