"""Exact certificates for Higher-arity interpolation, Python >= 3.9.

All arithmetic, including the continuum reduction, uses integers and rational
numbers. The geometric and entropy arguments are in the paper.
"""

from dataclasses import dataclass, replace
from fractions import Fraction as F


@dataclass(frozen=True)
class Data:
    A: F
    nu: F
    t: F
    c: F
    s: F
    Bmin: F
    sigma: F
    ncap: F
    p: F
    D1: F
    D2: F
    w0: F
    w1: F
    w2: F
    lam: F
    floor: F
    x1: F
    lam1: F
    x2: F
    lam2: F


def data(*rows):
    return Data(*(F(num) for row in rows for num in row.split()))


MAIN = data(
    "1.73183 .1340855 1.1340865 1.8659165 .536385 2.42212 .46408 .13409",
    ".38722 1.23 3.85 .1715 .6551 .1734 .44290 .418 .7558 .62408 .8162 1.1792",
)
CONSERVATIVE = data(
    "1.73186 .1340705 1.1340715 1.8659315 .536312 2.42220 .46408 .13408",
    ".38725 1.66 3.66 .2140 .6120 .1740 .44283 .403 .8184 .67575 .6942 .9877",
)
MARGIN = F("0.000010")
TAIL = F(6)


class Failed(Exception):
    pass


def check(ok, label):
    if not ok:
        raise Failed(label)


def truncate(x, places=12):
    """Decimal lower bound, for display only."""
    y = (x.numerator * 10**places) // x.denominator
    whole, frac = divmod(y, 10**places)
    check(y >= 0, "expected a nonnegative display value")
    return f"{whole}.{frac:0{places}d}"


def positive(x):
    return max(F(0), x)


def min_quad(a, b, c, left, right):
    """Global minimum of a*x^2+b*x+c on a closed interval."""
    check(left < right, "empty quadratic interval")
    points = [left, right]
    if a > 0 and left < -b / (2*a) < right:
        points.append(-b / (2*a))
    return min((a*x + b)*x + c for x in points)


def verify(d, conservative=False, show=True):
    A, nu, t, c, s = d.A, d.nu, d.t, d.c, d.s
    Bm, sig, cap = d.Bmin, d.sigma, d.ncap
    p, D1, D2 = d.p, d.D1, d.D2
    w0, w1, w2 = d.w0, d.w1, d.w2
    lam, f = d.lam, d.floor
    x1, l1, x2, l2 = d.x1, d.lam1, d.x2, d.lam2
    epsJ = F("0.3")
    check(all(type(v) is F for v in vars(d).values()), "rational input")
    check(1 < A < 2 and 0 <= nu < F(1, 2), "host exponents")
    check(1 < t < A and 3-t < c <= 2, "physical exponents")
    check(2 < Bm < (c*A-t)/(c-1), "slot threshold")
    check((c-1)/c < sig < F(2, 3), "class slope")
    check(nu < cap < (Bm-t)/c, "class cap")
    check(nu < s and s+nu < 1 and (A+s)/2+nu < A, "sampling")
    check(2*nu < epsJ < Bm-t and t+2*epsJ+nu < A+s, "projection")
    check(0 < p < 1 and 0 < D1 < D2, "cutoffs")
    check(min(w0, w1, w2) > 0 and w0+w1+w2 == 1, "blend weights")
    check(0 < f <= lam <= 1 and 0 < l1 <= 1, "single-slot weights")
    check(s < min(x1, x2) and max(x1, x2)+nu < 1, "higher arities")
    check(0 < l2 < min(2, Bm/t), "replica weight")
    check(not conservative or l2 < 1, "conservative range")
    shuffle = 2*x2-l2*t-max(2, c*l2)*nu
    check(shuffle > 0, "replica margin")

    mu = (2-c)/(3-c)
    h = 2*t/(3-c)
    a1, a2 = s/x1, s/x2
    K1 = w0 + w1*a1 + w2*a2
    L1 = 2*(1-K1) + w0*lam + w1*a1*l1 + w2*a2*l2
    G1 = 3*(1-K1) + w2*a2*c*l2

    def L2(B):
        return min(lam, max(f, 2*s/B))

    c1, c2 = 1-L1, 1-L2(Bm)
    check(0 < K1 < 1 and G1 >= 0, "blend signs")
    check(min(L1-G1, f) >= 0, "information")
    check(min(L1+K1-1, f) > 2*mu, "suffix")
    check(min(c1, c2) > 0, "high slopes")

    def avg(u, v):
        return p*u+(1-p)*v

    # The left limit equals the value at each cutoff.
    xi = A+s
    high = xi-s/2
    tests = [high]
    for u in (D1, D2):
        for right in (False, True):
            def term(D, cj, Gj):
                active = u < D if right else u <= D
                return cj*(xi+u) + (high-(cj+Gj)*u if active else 0)
            tests.append(avg(term(D1, c1, G1), term(D2, c2, F(0))))
    high_gap = min(tests)-h
    check(high_gap > MARGIN, "high margin")

    # Low objective = B-s-K*g-tau(B)+alpha(B)*(3*A+3*g-2*B)_+.
    K = avg(K1, F(1))

    def upper(B):
        return cap + sig*(B-Bm)

    def alpha(B):
        return avg(L1+K1-1, L2(B))-2*mu

    def tau(B):
        return avg(w0*positive(lam*B-2*s)+w1*a1*positive(l1*B-2*x1),
                   positive(f*B-2*s))

    def objective(B, g):
        return B-s-K*g-tau(B)+alpha(B)*positive(3*A+3*g-2*B)

    # Every listed abscissa is either a change in the active affine formula
    # or the intersection of two of the three possible minimizing edges.
    kinks = [2*s/lam, 2*s/f, 2*x1/l1, 3*A/2,
             (A+cap-sig*Bm)/(F(2, 3)-sig)]
    check(max(Bm, *kinks) < TAIL, "tail start")
    cuts = sorted({Bm, TAIL, *(x for x in kinks if Bm < x < TAIL)})
    minima = []
    for left, right in zip(cuts, cuts[1:]):
        mid = (left+right)/2
        # On this piece tau(B)=m*B+b and alpha(B)=u+v/B.
        m = (tau(right)-tau(left))/(right-left)
        b = tau(left)-m*left
        v = (alpha(left)-alpha(right))*left*right/(right-left)
        u = alpha(left)-v/left
        check(tau(mid) == m*mid+b and alpha(mid) == u+v/mid, "piece")
        for r, j in ((F(0), F(0)), (sig, cap-sig*Bm), (F(2, 3), -A)):
            # g=r*B+j. Only keep edges inside the strip.
            if not 0 <= r*mid+j <= upper(mid):
                continue
            check(all(0 <= r*x+j <= upper(x) for x in (left, right)), "edge")
            # On the active side, (3*A+3*g-2*B)_+ = d1*B+d0.
            d1, d0 = 3*r-2, 3*(A+j)
            if d1*mid+d0 < 0:
                d1 = d0 = F(0)
            # B times the surplus over h+MARGIN.
            aa = 1-K*r-m+u*d1
            bb = -s-K*j-b-h-MARGIN+u*d0+v*d1
            cc = v*d0
            for x in (left, mid, right):
                check((aa*x+bb)*x+cc == x*(objective(x, r*x+j)-h-MARGIN),
                      "quadratic identity")
            minima.append(min_quad(aa, bb, cc, left, right))
    check(min(minima) > 0, "low margin")
    slope = 1-K*sig-avg(w0*lam+w1*a1*l1, f)
    tail_gap = TAIL-s-K*upper(TAIL)-tau(TAIL)-h
    check(slope > 0 and tail_gap > MARGIN, "infinite tail")

    # Integer assembly, including both multiplicity regimes.
    R, R0, tc, d0 = map(F, ("1.73", "1.2", "1.54", "1.32"))
    delta = nu+F("0.0001")
    c0, C, ub = F("2.000001"), F(10**7), F("1.000001")
    check(1-A/2 < nu and 1 < R0 < R < A and R+nu < 2, "host range")
    check(2 < c0 < 3 < C and 1 < ub < t < tc < F("1.55") < R, "contact range")
    check(1+nu < t and nu < delta and 1+2*nu < tc, "row exponents")
    check(t+delta < tc-2*nu and t+delta < d0 < tc-nu, "names")
    check(t+4*delta < R, "rank")
    z = 1-c0/C
    check(3*z > c0, "mask")
    bounded = (3-(3-c)*ub/t)*z-c0
    growing = (3-(3-c)/t)*z-c0
    check(min(bounded, growing) > 0, "contradictions")
    if show:
        expected = (5, 12) if conservative else (6, 13)
        check((len(cuts)-1, len(minima)) == expected, "reported counts")
        check(L1-G1 > (F("0.0002865") if conservative else F("0.0001199")),
              "reported information margin")
        check(min(minima) > (F("0.00000034") if conservative else F("0.000035")),
              "reported quadratic minimum")
        check(slope > F("0.18"), "reported slope")
        check(bounded > F("0.00000024") and growing > F("0.00000124"),
              "reported contradictions")
        check((c*l2 < 2) if conservative else (l2 > 1 and c*l2 > 2),
              "reported replica regime")
        print(f"A = {A}  ({'conservative' if conservative else 'main'})")
        print(f"  lambda_2 = {l2}, c*lambda_2 = {c*l2}, replica margin = {shuffle}")
        print(f"  K_1 = {K1}, Lambda_1 = {L1}, Gamma_1 = {G1}")
        print(f"  high infimum minus h = {high_gap}")
        print(f"  {len(cuts)-1} intervals, {len(minima)} edge quadratics")
        print(f"  least B*(G-h-margin) on checked edges = {min(minima)}")
        print(f"  tail slope = {slope}, tail gap at B = 6 is {tail_gap}")
        print(f"  v+4*delta = {t+4*delta}, R = {R}")
        for name, value in (("information", L1-G1), ("high", high_gap),
                            ("low, certified", MARGIN), ("bounded", bounded),
                            ("growing", growing)):
            print(f"  {name} margin >= {truncate(value)}")


def negative_controls():
    # Each alteration must be rejected at its designated check.
    cases = [
        ("slot threshold", dict(Bmin=F("2.43"))),
        ("class slope", dict(sigma=F("0.46"))),
        ("blend weights", dict(w1=F("0.6552"))),
        ("higher arities", dict(x1=MAIN.s)),
        ("replica weight", dict(lam2=F(2))),
        ("replica margin", dict(lam2=F("1.19"))),
        ("information", dict(w1=F("0.6251"), w2=F("0.2034"))),
        ("high margin", dict(D2=F("1.24"))),
        ("low margin", dict(Bmin=F("2.38"))),
    ]
    for expected, patch in cases:
        try:
            verify(replace(MAIN, **patch), show=False)
        except Failed as exc:
            if str(exc) != expected:
                raise
        else:
            raise Failed(f"negative control accepted: {expected}")
    # Endpoints alone would accept this polynomial, which dips below zero.
    check(min_quad(F(1), F(-4), F(3), F(0), F(4)) == -1, "quadratic control")
    print(f"Negative controls: {len(cases)} parameter rejections and 1 interior minimum")


if __name__ == "__main__":
    print(f"Common margin = {MARGIN}. Display decimals rounded downward.")
    verify(MAIN)
    verify(CONSERVATIVE, conservative=True)
    negative_controls()
    print("PASS")
