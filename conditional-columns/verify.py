#!/usr/bin/env python3
"""Exact checks for Conditional columns and three-term progressions.

Requires Python 3.9 or later. This checks rational parameters, the
piecewise affine estimates and the interval costs. The analytic
estimates used to obtain the gains are proved in the paper.
"""
from fractions import Fraction as Q
import sys

if sys.flags.optimize:
    raise SystemExit("Run without -O. The checks use assertions.")

A, t, s = map(Q, ("1.7109", "1.0000001", ".578725"))
nu, cap, sigma = map(Q, (".1445501", ".1445502", ".5000001"))
Bmin, epsJ = Q("2.4217998"), Q(".30")
a, P = A/3, 3*A/2
Xi, H, Ht = A+s, A+s/2, A+a/2
c, w = map(Q, (".5051991170", ".2294473457"))
margin = Q(1, 50000)
clip = Q(".0000002")
x2, l2 = Q(".6445511"), Q(".999999")

# Each row gives the gap below s, mass, chord deficit and second weight.
rows = """
.110 .0047106846 .2172681186 .1354835069
.090 .0266581697 .0666832714 .2758169963
.075 .0056008345 .0615926622 .2818961050
.062 .0082220063 .0569356748 .2870827061
.050 .0155472620 .0524393501 .2918042797
.039 .0117026454 .0000023253 .0000020000
.031 .0117403458 .0008496688 .0056427540
.024 .0166638003 .0420647143 .3018228416
.019 .0198808770 .0399726639 .3037170795
.015 .0278131895 .0382769378 .3052250852
.012 .0392184330 .0369923435 .3063518098
.010 .0211786316 .0361298818 .3071009315
.008 .0003616420 .0352625860 .3078484369
"""
experiments = []
for row in rows.strip().splitlines():
    gap, mass, u, q = map(Q, row.split())
    b = s-gap
    x1 = (1-q)*b/(1-u-q*b/x2)
    lm, z = 2*b/P, l2*b/x2
    L = 2*u+(1-q)*lm+q*z
    G = 3*u+2*q*z
    experiments.append((b, mass, u, q, lm, x1, L, G))
scales = [e[0] for e in experiments]+[s]
r = 1-c-w-sum(e[1] for e in experiments)

# C
flag = Q("2.289575")
lc = 2*s/P
rc = Xi/s
ccost = (rc+1)*(1-1/(2*rc))
tc = lc**2/((ccost+lc)*(2-lc))
ac = lc-(2-lc)*tc
j = Q(".19")
slope_bonus = lc*j/P
offset_bonus = slope_bonus*j/2
max_bonus = slope_bonus-offset_bonus/(2*P-2*Bmin)
knot = P-j/4

# W
lw, uw, rho = map(Q, (".4076", ".29615", ".1088417351"))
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
    assert len(experiments) == 13 and min(c, w, r) > 0
    assert scales[0]-s/2 == Q('.1793625') > nu and all(i < j for i, j in zip(scales, scales[1:]))
    assert max(e[5] for e in experiments)+nu+3*Q(1, 10**11) < A-20*Q(1, 10**11)
    assert 1 < t < A < 2 and 3-t < 2 and 2 < Bmin < 2*A-t
    assert 0 < nu < cap < (Bmin-t)/2 and Q(1, 2) < sigma < Q(2, 3)
    assert 2*nu < epsJ < Bmin-t and 0 < a < s
    eps = Q(1, 10**11)
    eta, rank, outer, B0 = 4*eps, A-20*eps, A-10*eps, Bmin+eps
    assert 0 < eps < eta/2 and t < Q("1.64") < rank < outer < A
    assert Bmin < B0 < 2*outer-t and A-rank+3*eps < cap-nu
    assert (B0-t)/2 > nu+10*eps and max(x2, xw, s, a)+nu+3*eps < rank
    for scale in scales+[a]:
        xi = A+scale-2*eta
        h = xi-scale/2
        assert nu < scale/2 and scale+nu < 1
        assert (A+scale)/2+nu < Q("1.5") < A
        assert xi > t+2*epsJ+eps+nu and xi > Q("2.14")
        assert xi-h/Q("1.99") > h/2+nu
    assert 0 < l2 < min(1, Bmin/t) and 2*x2-l2*t-2*nu == Q(".0000029000001")
    for b, mass, u, q, lm, x1, L, G in experiments:
        assert mass > 0 and 0 < q < 1 and 0 < u < 1
        assert 1-u == (1-q)*b/x1+q*b/x2
        assert b < min(x1, x2) <= max(x1, x2) < 1-nu
        assert 0 < lm < lm*x1/b < 1 and 0 < G < L < 1
        assert 0 < 1-L+G < 1 and L-u > 0
    assert s < xw < 1-nu
    print("Masked estimates", len(experiments), "and final mass", display(r))
    assert 1/rc < lc < (rc+1)/(2*rc) and 0 < flag < Xi-2*eta < Xi < 4*s
    # Kernel band, depth and trace interpolation.
    kappa = 1-1/(2*rc)
    depth = lc/(kappa+lc/(rc+1))
    gain = lc*depth/(rc+1)
    assert gain == lc-kappa*depth == (2-lc)*tc
    for v in (0, depth/(rc+1)):
        assert ((2*rc*lc-rc-1)*v+(1-lc)*depth)/(rc-1) >= gain
    assert 0 < lw < lw*xw/s < 1 and 0 < Gw < Lw < 1
    assert Lw == Q(".9999") and Gw == Q(".88845") and Lw-Gw == Q(".11145")
    assert 0 < rho < rho+(1-rho)/500 < Q(1, 9) < Lw-Gw
    assert min(ac, aw, tc, tw) > 0
    assert Q("1.3")+nu+Q(".1") < Q("1.64")
    assert Q("2.02") < Q("2.05") < Q("2.09") < Q("2.14") < A+a
    print("Packing, scales, columns and mixed interpolation passed.")
    print("Inverse half-orders", *(display(x) for x in
                                  (rho+(1-rho)/500, Q(1, 9), Lw-Gw)))


def support():
    assert 0 < 23*Q(1, 10**11) < clip
    assert 0 < j < 2*(P-Bmin) and 0 < max_bonus < 1-lc
    assert Bmin < knot < P and slope_bonus*(2*P-2*knot) == offset_bonus
    # 2P x times the difference between lc*x/(2P)
    # and slope_bonus-offset_bonus/x equals lc*(x-j)^2.
    assert 2*P*slope_bonus == 2*lc*j and 2*P*offset_bonus == lc*j*j
    assert (1+tc)*(1-lc-max_bonus)+2*tc/3 > 0
    print("Conditional column support passed. Maximum weight", display(max_bonus))


def columns():
    # Both pieces are linear in the difference and the extra saving.
    # Use the boundary ray and one interior direction for each piece.
    cutoff = -ccost/(lc+ccost)
    k = 2*tc/lc
    for difference, extra_gain in ((cutoff, Q(1)), (Q(1), Q(0))):
        b = (rc+1)*(lc*difference+2*extra_gain)/(2*lc+ccost*(2-lc))
        alpha = (difference+(1-1/(2*rc))*b)/2
        value = (tc*difference+k*extra_gain)/(1+tc)
        assert b >= 0 and alpha >= 0
        assert lc*b/(rc+1) == value == lc*alpha-(1-1/(2*rc))*b+extra_gain
        assert difference-(2-lc)*alpha+extra_gain == value
    for difference, extra_gain in ((cutoff, Q(1)), (Q(-1), Q(0))):
        b = (rc+1)*extra_gain/(lc+ccost)
        assert lc*b/(rc+1) == extra_gain-(1-1/(2*rc))*b
        assert lc*b/(rc+1) >= (tc*difference+k*extra_gain)/(1+tc)
    print("Column balance on both cones passed.")


Y = sum(m*(1-L) for b, m, u, q, lm, x1, L, G in experiments)
Y -= w*Lw/(1-rho)+c*(1+tc)*max_bonus
base = (1-r)*H+r*Ht-2*t
E = (A+clip-sigma*Bmin)/(Q(2, 3)-sigma)
Bw = 2*s/lw


def high(d):
    y = Y*d+w*pos(d-Xi)/(1-rho)
    y += c*(1-lc)*((1+tc)*min(flag, d)+2*tc/lc*pos(d-flag))
    for b, m, u, q, lm, x1, L, G in experiments:
        y -= m*min(H, pos(d-A-b))
    return base+y


def final_label():
    omitted = Y+c*(1+tc)*(1-lc)+w/(1-rho)
    tail = Y+c*2*tc/lc*(1-lc)+w/(1-rho)
    f = r/3-2*w*tw/3
    cover = c*ac+w*aw-r/2+sum(e[1]*e[6] for e in experiments)
    assert omitted > Q(".35244") and tail > Q(".10126")
    assert f > Q(".0000026168") and cover > Q(".45236")
    assert Bt == Q("6.9881501") < Bc and Ht+a == P
    ends = {Q(0), flag, Xi}
    for b in scales[:-1]:
        ends.update((A+b, A+b+H))
    assert len(ends) == 29 and high(max(ends)+1)-high(max(ends)) == tail
    value, arg = min((high(d), d) for d in ends)
    assert value > Q('.0000261682') > margin and arg == 0
    print("Omitted, tail price, cover, terminal slope",
          *(display(x) for x in (omitted, f, cover, tail)))
    print("High excess and minimizing d at 29 knots", display(value), display(arg))
    print("Base, Y, Bt, Bc", *(display(x) for x in (base, Y, Bt, Bc)))


def by_label(i):
    # i counts the masks at which this label is already high.
    upper = experiments[i:]
    earlier = experiments[:i]
    h = A+scales[i-1]-s/2 if i else H
    linear = c*(1+tc/3)+w*(1+tw/3)+sum(e[1] for e in upper)
    cost = (c*(1+tc)+w*(1+tw))*s+sum(e[1]*e[0] for e in upper)
    cost -= h*sum(e[1] for e in earlier)
    slope = c*(1+tc)+w*(1+tw)*(1-uw)+sum(e[1]*(1-e[2]) for e in upper)
    cover = c*ac+w*aw+sum(e[1]*(e[6]-e[2]) for e in upper)
    cover += sum(e[1]*e[6] for e in earlier)
    pivot = c*(1+tc)*lc+sum(e[1]*(1-e[3])*e[4] for e in upper)
    coeff = sum(e[1]*(1-e[6]) for e in earlier)
    return h, linear, cost, slope, cover, pivot, coeff


def low(i, B, g, d):
    h, linear, cost, slope, cover, pivot, coeff = by_label(i)
    value = linear*B-cost-slope*g+cover*pos(3*A+3*g-2*B)-pivot*pos(B-P)
    value += 2*c*(1+tc)*slope_bonus*pos(knot-B)-w*(1+tw)*pos(lw*B-2*s)
    value += r*(Ht-pos(P+g-B))-2*t+coeff*d
    for b, m, u, q, lm, x1, L, G in experiments[:i]:
        value -= m*min(h, pos(d-A-b))
    return value


def capped(B):
    return min(clip+sigma*(B-Bmin), pos(2*B/3-A))


def labels():
    assert Bmin < knot < P < Bw < E
    assert Xi < Bmin
    print("Label, minimum excess, B, d, final B slope")
    count = 0
    least = []
    for i in range(len(scales)):
        h, linear, cost, slope, cover, pivot, coeff = by_label(i)
        assert 0 < slope and 0 < 3*cover-slope-r
        ends = [A+b+h for b in scales[:i]]
        assert all(E < z for z in ends)
        # Up to E the d dependence is concave, so use d=0 or d=B.
        values = [(low(i, B, capped(B), d), B, d)
                  for B in (Bmin, knot, P, Bw, E)
                  for d in ((0, B) if i else (0,))]
        # Beyond E increase B only as needed to permit d.
        ray = linear-slope*sigma-pivot-w*(1+tw)*lw
        assert low(i, E+1, capped(E+1), 0)-low(i, E, capped(E), 0) == ray
        assert ray > Q(".0594")
        # At B=d >= E the only remaining knots are the ends.
        values.extend((low(i, B, capped(B), B), B, B) for B in ends)
        assert ray+coeff > 0
        count += len(values)
        value, B, d = min(values)
        assert value > Q(".0000261681") > margin
        if i == 12:
            assert d == B == Q("4.2408875")
        least.append(value)
        print(i+1, *(display(x) for x in (value, B, Q(d), ray)))
    print("Low tests", count, "least excess", min(least))
    assert count == 226 and min(least) == least[12]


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
    assert limit == Q(10000, 37109) > Q(125, 464)
    # Comparison with the two-experiment thresholds in [D].
    assert Q(500000, 1856413) < Q(80, 297) < Q(1168141, 4336282) < limit
    print("Interval transfer passed. Strict limiting threshold", limit)
    print("Difference from the previous threshold", limit-Q(125, 464))


def lean_data():
    """Reconstruct the two integer scales and every literal used in Gains.lean."""
    from math import lcm

    def den(xs):
        return lcm(*(x.denominator for x in xs))

    heights = [by_label(i)[0] for i in range(len(scales))]
    starts = [A+e[0] for e in experiments]
    unit = 3*10**7*den([A, t, P, Ht, H, Bmin, clip, knot, Bw, E, flag, Xi,
                        margin]+heights+starts)
    factors = [r, w*(1+tw)*lw, 2*c*(1+tc)*slope_bonus, Y, base,
               c*(1-lc)*(1+tc), c*(1-lc)*2*tc/lc, w/(1-rho)]
    coeffs = [by_label(i)[1:] for i in range(len(scales))]
    masses = [e[1] for e in experiments]
    scale = den(factors+masses+[x for xs in coeffs for x in xs])

    def integer(x):
        assert x.denominator == 1
        return str(int(x))

    lines = ["-- BEGIN exact data"]

    def bind(name, value):
        lines.append(f"def {name} : Int := {integer(value)}")

    bind("unit", unit)
    bind("scale", scale)
    for name, x in zip(("A", "t", "P", "Ht", "H", "bmin", "clip", "knot",
                        "Bw", "E", "flag", "Xi", "margin"),
                       (A, t, P, Ht, H, Bmin, clip, knot, Bw, E, flag, Xi, margin)):
        bind(name, unit*x)
    for name, x in zip(("tailMass", "wLoss", "bonus", "Y", "base",
                        "head", "middle", "skip"), factors):
        bind(name, scale*x)
    lines.append("def starts : List (Int × Int) := [")
    lines.append(",\n".join(f"  ({integer(unit*z)}, {integer(scale*m)})"
                            for z, m in zip(starts, masses))+"]")
    lines.append("def labels : List Line := [")
    entries = []
    for h, xs in zip(heights, coeffs):
        entries.append("  ⟨"+",\n   ".join([integer(unit*h)]+
                                            [integer(scale*x) for x in xs])+"⟩")
    lines.append(",\n".join(entries)+"]")
    lines.append("-- END exact data")
    return "\n".join(lines)


def compare_data():
    from pathlib import Path
    data = (Path(__file__).resolve().parent/"lean"/"Gains.lean").read_text(encoding="utf8")
    assert "\n"+lean_data()+"\n" in data
    print("Integer inputs in Gains.lean agree with the rational certificate.")


def controls():
    # Deliberately violate individual constraints.
    assert Y < 0
    assert Y+c*2*tc/lc*(1-lc) < 0
    assert r/4 < 2*w*tw/3
    assert rho+(1-rho)/300 > Q(1, 9)
    no_bonus = low(0, Bmin, 0, 0)-2*c*(1+tc)*slope_bonus*(knot-Bmin)
    assert no_bonus < 0
    old = (A+cap-sigma*Bmin)/(Q(2, 3)-sigma)
    assert low(0, old, 2*old/3-A, 0) < 0
    i = len(experiments)
    h = by_label(i)[0]
    assert low(i, P, 0, h+A+scales[i-1]) < 0
    assert base < Q(".00003")
    assert 2*(x2-Q(".000002"))-l2*t < 2*nu
    print("Nine negative controls passed.")


if __name__ == "__main__":
    parameters()
    support()
    columns()
    final_label()
    labels()
    interval()
    controls()
    compare_data()
