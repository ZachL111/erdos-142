#!/usr/bin/env python3
"""Exact checks for Weighted sampling for three-term progressions.

Run python3 -I -B verify.py in a stock Python 3.10 or newer installation.
The two tables use exact decimals. No floating point operations or optimizer
are used. The last section below is a finite covering of an unbounded domain.
"""

from fractions import Fraction as Q
from functools import reduce
from math import gcd, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
A = Q("1.637")
P = 3*A/2
EPS = Q("0.0000001")
GAP = Q(1, 8000)
WIDTHS = tuple(map(Q, ".64 .71 .78 .85 .92 .99 1.05 1.12".split()))
COLUMNS = tuple(zip(
    map(Q, ".001 .004 .009 .017 .030 .046".split()),
    map(Q, "1.00001 .99905 .99605 .99105 .98305 .97005".split())
))


def require(test, *info):
    if not test:
        raise ValueError(*info)


def read_table(name, header):
    fields, *rows = (HERE / name).read_text(encoding="ascii").splitlines()
    require(fields.split("\t") == header.split(), "wrong header", name)
    for row in rows:
        values = row.split("\t")
        require(len(values) == len(header.split()), "bad row", name, row)
        yield values


def read_cases():
    data = {}
    for n, t, cuts in read_table("cuts.tsv", "n t cuts"):
        n, t = Q(n), Q(t)
        require(n not in data, "repeated column", n)
        data[n] = (t, tuple(map(Q, cuts.split())), [])
    require(tuple((n, t) for n, (t, _, _) in data.items()) == COLUMNS, "columns")
    for n, kind, a, second, weight in read_table("weights.tsv", "n type a parameter weight"):
        require(Q(n) in data, "unknown column", n)
        data[Q(n)][2].append((kind, Q(a), Q(second), Q(weight)))
    return [(t, n, cuts, rows) for n, (t, cuts, rows) in data.items()]


def last_column():
    # Common contact comparison, then the single-cut case.
    n, t, a = Q(".182"), Q(".95455"), A/3
    prev = COLUMNS[-1][0]
    base = 2*A-t-EPS
    require(1-A/2 < n < Q(1, 2) and Q("1.62") < A and Q("1.62")+n < 2,
            "contact")
    require(1+Q(".185") < Q("1.22") and Q("1.22")+2*n < Q("1.60"),
            "probe lengths")
    require(t > 1-prev and prev < n and 2*n < Q(".37") < base-t, "last interval")
    require(t+Q(".74")+n < A+a and a/2 > n and a+n < 1, "last lists")
    require(a-n > max(0, 3*A-2*base) and Q("2.05") < A+a, "last prices")
    require((A+a)/2+n < Q("1.5") < A and Q("1.30")+n < Q("1.60") < A,
            "last support")
    require(7*A/6-2*t > Q(".0007") > GAP, "last margin")


def check_grid(t, n, cuts, previous):
    base = 2*A-t-EPS
    require(n > previous and t > 1-previous, "coverage", n, previous)
    require(len(cuts) >= 2 and tuple(sorted(set(cuts))) == cuts, "cuts", n)
    a, S = cuts[0], cuts[-1]
    require(2*n < Q(".30") < base-t and Q("1.30")+n < Q("1.60") < A, "ranks")
    require(a == Q(".378") and 8*n < a < S and S+n < 1, "positive labels")
    require(A-t/2-n > max(Q("1.0909"), t, S+n), "interpolation")
    require(t+Q(".60")+n < A+a and (A-S)/2 > 4*n and 2*a-S/2 > 3*n,
            "proposal counts")
    require(A/2+S+n <= Q("1.8055") < Q("1.92") < A+a, "mask")
    require((A+S)/2+n < Q("1.5") < A, "marginal")
    return max(0, 3*A-2*base)


def empirical(a, m, t, n, S, cap):
    """Check a T row. Here m is gamma, u is w_0, R is R_a."""
    be, xi, r = 2-m, A+a-n, a-Q(".001")
    R = xi-n
    require(Q(".2") <= m <= Q(".285") and 0 < r < Q(".58"), "empirical row")
    require(xi > Q("2.012") and xi > S and a-n > cap, "first power")
    require(a-n > m*(R-r) and be*(xi-8*n) > 3*m*r, "pair and triple")
    require((1-m)*(a-n) > m*n and m*(A+(a+S)/2) < R, "auxiliary histories")
    u = min(a+(1-m)*(A-t-2*n), a/m)
    require(a+n < u < A and A-u > S-a and 0 < 1-(a+n)/u <= 1-m, "chord")
    for w in (u,) + WIDTHS:
        if a+n < w <= u:
            require(2*A-t-EPS-a-n > A-w and 0 < 1-(a+n)/w <= 1-m,
                    "admissible width", w)
    return m, u


def weigh(t, n, cuts, rows, previous):
    S = cuts[-1]
    cap = check_grid(t, n, cuts, previous)
    for key in ("b", "s", "O"):
        require(sum(k == key for k, *_ in rows) == 1, "multiplicity", key)
    mass = sum(w for k, _, _, w in rows if k in ("C", "T", "Z", "R", "O"))
    require(mass > 0, "no test mass")
    b = s = V = Y = K = omitted = Q(0)
    entries = []
    for k, a, p, raw in rows:
        require(k in ("C", "Z", "O", "R", "T", "b", "s"), "row type", k)
        require(raw < 0 if k == "s" else raw > 0, "weight sign", k)
        require(a in cuts if k in ("C", "T", "Z", "R") else a == 0, "cut", k)
        require(p == 0 or k in ("Z", "T"), "unused parameter", k)
        w = raw / mass
        if k == "b":
            b = w
        elif k == "s":
            s = w
        else:
            pars = ()
            if k in ("C", "Z"):
                require(a >= Q(".47") and A+a-(A+a/2)/Q("1.99") > (A+S/2)/2+n,
                        "trace", a)
            if k == "C":
                lam = 2*(a-n)/P
                r = (A+(a+S)/2)/a
                th = lam*lam / ((r+Q(1, 2)-1/(2*r)+lam)*(2-lam))
                y = (1+th)*(1-lam)
                rise = (2*th/lam-1-th)*(1-lam)
                coeff = lam-(2-lam)*th
                require(1/r < lam < (1+1/r)/2, "projection", a)
                require(0 < coeff < 1 and rise < 0 < y+rise and 0 < 2*th < lam,
                        "column coefficients", a)
                pars = (lam, th, y, rise)
                V += w*coeff
                Y += w*y
                K += w*y
            elif k == "T":
                pars = empirical(a, p, t, n, S, cap)
                V += w*p
                omitted += w*(2-p)/(2*(3-p))
            elif k == "Z":
                require(p in cuts and Q(1, 2) < a < p, "prefix", a, p)
                V += w
                pars = (p,)
            elif k == "R":
                V += w*2*a
                Y += w*(1-2*a)
                omitted += 2*w/3
            else:
                V += w
            entries.append((k, a, w, pars))
    require(0 < b < Q(4, 3) and s < 0, "special coefficients", n)
    require(min(V+s-b, omitted-b/2, Y-s, K-s) > Q(1, 25000),
            "global or omission coefficient", n)
    return b, s, V+s-b, entries


# Homogeneous expressions. The three inputs are (1, 1/B, g/B).
# A node is an operation on two integral multiples of earlier nodes.
# Common positive rational factors stay outside the nodes.
class Expr:
    __slots__ = ("node", "coef")

    def __init__(self, node, coef=1):
        self.node = node
        self.coef = Q(coef)

    def __neg__(self):
        return Expr(self.node, -self.coef)

    def __mul__(self, r):
        require(isinstance(r, (int, Q)), "nonrational multiplier", r)
        return Expr(self.node, self.coef*r)

    __rmul__ = __mul__

    def __truediv__(self, r):
        return self*(Q(1)/r)

    def __add__(self, r):
        return combine("+", self, r)

    __radd__ = __add__

    def __sub__(self, r):
        return self+(-r)

    def __rsub__(self, r):
        return -self+r


one, h, g = map(Expr, range(3))


def as_expr(x):
    return x if isinstance(x, Expr) else one*x


def begin():
    global nodes, keys
    nodes = {}
    keys = [None]*3


def combine(op, x, y):
    left, right = as_expr(x), as_expr(y)
    if op == "+":
        if not left.coef:
            return right
        if not right.coef:
            return left
        if left.node == right.node:
            return Expr(left.node, left.coef+right.coef)
    if (left.node, left.coef) > (right.node, right.coef):
        left, right = right, left
    c, e = left.coef, right.coef
    if not c and not e:
        return one*0
    den = lcm(c.denominator, e.denominator)
    k = c.numerator*(den//c.denominator)
    m = e.numerator*(den//e.denominator)
    factor = gcd(k, m)
    key = (op, left.node, right.node, k//factor, m//factor)
    if key not in nodes:
        nodes[key] = len(keys)
        keys.append(key)
    return Expr(nodes[key], Q(factor, den))


def hi(x, y):
    return combine(">", x, y)


def lo(x, y):
    return combine("<", x, y)


def pos(x):
    return hi(x, 0)


def allocate(slope, zeds):
    """One lower bound for the positive parts and the current d coefficient."""
    require(slope >= 0, "negative slope")
    val = 0*one
    for a, c2, weight, step in sorted(zeds, key=lambda z: (-z[0], z[1])):
        if not slope:
            break
        share = min(slope, weight)
        require(0 <= share <= weight, "allocation")
        val += share*step
        slope -= share
    return val


def active(t, n, cuts, j, params):
    """Subtract the claimed gap, eliminate d and divide the result by B."""
    b, s, alpha, rows = params
    u = cuts[j-1] if j else Q(0)
    S = cuts[-1]
    v = cuts[j] if j < len(cuts) else S
    D = pos(3*A*h+3*g-2)
    e = n*(h+g/(A-t/2-n))
    H = (A+u/2)*h

    def weighted(a, m, U):
        # m is gamma, U is w_0. The two individual center choices use
        # different E and terminal cost z. Both have the same inner hinge.
        tau = 1-m
        be = 1+tau
        r = a-Q(".001")
        xi = A+a-n
        cap = xi-n
        c = 1-(a+n)/U
        X = 1-(a+n)*h-g
        a0 = a-n

        def direct(E, z):
            first = X+c*g-pos(m-2*a0*h)
            opts = []
            widths = {min(U, w) for w in (U,)+WIDTHS if min(U, w) > a+n}
            for w in [0]+sorted(widths):
                ch = 1-(a+n)/w if w else Q(0)
                require(0 <= ch <= tau, "bonus", a, w)
                J = A-w
                trial = first
                for ell in (Q(0), m):
                    k = 2*a0 if ell else Q(0)
                    base = X+E*h-ell*(1+E*h)+k*h
                    trial = lo(trial, (base+ch*g)/(2-ell))
                    trial = lo(trial, (base+ch*(g+(J+E)*h))/(2+ch-ell))
                opts.append(trial)
            return reduce(hi, opts)-pos(m-2*z*h)

        q = max(0, u-a)
        require(A-U > q, "uncapped bonus", u, a)
        y = q*h
        hinge = a0*h-m*(1-y)/2
        low = be*y+hi(1-y-a*h-g+lo(tau*pos(D-y), lo(hinge, 2*hinge)),
                      X-y+c*g-pos(-2*hinge))
        raw = low
        if u >= a:
            raw = reduce(lo, (cap*h, H-n*h+tau*D, (be*(A+u)+m*r)*h/2,
                              ((be*xi+m*r)/2+be*q)*h, low))
        pay = hi(be*(1-t*h)/(2*(1+be)), hi(raw, direct(xi-1, 1-n)))
        if u >= a and j < len(cuts):
            pay = hi(pay, lo(direct(xi-v, v), lo(cap*h, 2*cap*h-m)))
        return pay

    def supported(a, c2):
        step = lo(H+a*h/2, 1-max(c2, v)*h-(1-c2)*e)
        if u >= c2:
            step = lo(step, (A+(u+c2)/2-n)*h)
        if j == len(cuts):
            step = lo(step, 2*(1-e)/3)
        return step

    total = b*(3*t*h-1)/2+alpha*D-(2*t+GAP)*h
    slope = -s
    knots, zeds = [], []
    for k, a, w, args in rows:
        if k == "T":
            f = weighted(a, *args)
        elif k == "O":
            f = A*h+hi(g, u*h/2)
        elif k == "R":
            f = 1-a*h
            if u >= a:
                f = hi(2*f/3, lo(f, A*h+g))
            f -= (1-a)*e
        elif k == "C":
            lam, th, y, rise = args
            if u < a:
                f = 1+th/3-(1+th)*(a*h+g+pos(lam-2*(a-n)*h))
            else:
                f = H
                slope += w*y
                knots.append((A+(u+a)/2-Q(".00005"), w*rise))
        elif k == "Z":
            if u < a:
                f = 1-a*h-(1-a)*e
            else:
                zeds.append((a, args[0], w, supported(a, *args)))
                continue
        else:
            raise ValueError(k)
        total += w*f

    # The initial line and all the lines obtained by crossing thresholds.
    intercept = Q(0)
    lines = []
    for knot, jump in [(Q(0), Q(0))]+sorted(knots):
        slope += jump
        intercept -= knot*jump
        require(slope > 0 and jump <= 0, "column envelope", t, u)
        lines.append(intercept*h+allocate(slope, zeds))
    return total+reduce(lo, lines)


def plan(expr):
    """Push signs to the inputs and remove common positive factors.

    Code 0 adds. Code 1 takes a maximum, code -1 a minimum.
    """
    memo = {(i, s): i+(3 if s < 0 else 0) for i in range(3) for s in (1, -1)}
    code = []

    def pull(i, s):
        if (i, s) in memo:
            return memo[i, s]
        op, x, y, k, m = keys[i]
        k *= s
        m *= s
        ix = pull(x, -1 if k < 0 else 1)
        iy = pull(y, -1 if m < 0 else 1)
        require(op in ("+", ">", "<"), "operation", op)
        how = 0 if op == "+" else (s if op == ">" else -s)
        a = memo[i, s] = len(code)+6
        code.append((how, ix, iy, abs(k), abs(m)))
        return a

    require(expr.coef != 0, "zero target")
    last = pull(expr.node, 1 if expr.coef > 0 else -1)
    return code, last, abs(expr.coef)


def lower(compiled, vertices):
    """Compute one affine lower bound. A maximum uses one entire triple."""
    code, last, _ = compiled
    v = list(zip(*vertices))
    v.extend([tuple(-x for x in p) for p in v])
    for op, i, j, k, m in code:
        a, b, c = v[i]
        d, e, f = v[j]
        if op == 0:
            v.append((k*a+m*d, k*b+m*e, k*c+m*f))
        elif op < 0:
            v.append((min(k*a, m*d), min(k*b, m*e), min(k*c, m*f)))
        elif k*(a+b+c) >= m*(d+e+f):
            v.append((k*a, k*b, k*c))
        else:
            v.append((m*d, m*e, m*f))
    return v[last]


EDGES = ((0, 1), (0, 2), (1, 2))


def verify(root, compiled, limit=65):
    stack = [(root, 0)]
    leaves = deepest = 0
    while stack:
        points, dep = stack.pop()
        vals = lower(compiled, points)
        if min(vals) > 0:
            leaves += 1
            deepest = max(deepest, dep)
            continue
        require(dep < limit, "no certificate by depth", dep, points, vals)

        def length(pair):
            p, q = points[pair[0]], points[pair[1]]
            return 4*(p[1]-q[1])**2+(p[2]-q[2])**2

        i, j = max(EDGES, key=length)
        mid = tuple(a+b for a, b in zip(points[i], points[j]))
        twice = [tuple(2*a for a in p) for p in points]
        for cut in (i, j):
            child = twice.copy()
            child[cut] = mid
            stack.append((child, dep+1))
    return leaves, deepest


def integer_triangle(a, b, c):
    den = lcm(*(x.denominator for p in (a, b, c) for x in p))

    def corner(p):
        x, y = p
        require(0 <= x and 0 <= y and (x*den)%1 == (y*den)%1 == 0, "vertex", p)
        return den, int(x*den), int(y*den)

    return list(map(corner, (a, b, c)))


def region(t, u):
    base = 2*A-t-EPS
    end = 1/max(base, A+u-EPS)
    require(0 < end <= 1/base and 6*A > 3*base, "domain")
    switches = sorted({Q(0), end, min(end, 1/P), min(end, 1/(6*A-3*base))})

    def heights(z):
        top = (1-base*z)/2
        middle = min(top, max(Q(0), Q(2, 3)-A*z))
        return Q(0), middle, top

    area2 = Q(0)
    for x, X in zip(switches, switches[1:]):
        left, right = heights(x), heights(X)
        for i in range(2):
            a, b = (x, left[i]), (X, right[i])
            c, e = (X, right[i+1]), (x, left[i+1])
            if c != b:
                area2 += (X-x)*(c[1]-b[1])
                yield integer_triangle(a, b, c)
            if e != a:
                area2 += (X-x)*(e[1]-a[1])
                yield integer_triangle(a, c, e)
    require(area2 == end*(1-base*end/2), "polygon area")


def check_case(t, n, cuts, params):
    leaves = depth = 0
    for j, u in enumerate((Q(0),)+cuts):
        begin()
        formula = plan(active(t, n, cuts, j, params))
        roots = list(region(t, u))
        require(len(roots) > 0, "empty region")
        for tri in roots:
            count, level = verify(tri, formula)
            leaves += count
            depth = max(depth, level)
    print("n", n, "margin", GAP, "leaves", leaves, "depth", depth, flush=True)
    return leaves, depth


def reject(name, operation):
    try:
        operation()
    except ValueError:
        return
    raise ValueError("negative control accepted", name)


def controls(case):
    t, n, cuts, rows = case
    reject("repeated cut", lambda: weigh(t, n, cuts+cuts[-1:], rows, 0))
    reject("empty mix", lambda: weigh(t, n, cuts, [], 0))
    for kind, name, change in [
        ("T", "no packet", lambda a, c, w: (a, Q(0), w)),
        ("R", "unused field", lambda a, c, w: (a, Q(1), w)),
        ("T", "negative test", lambda a, c, w: (a, c, -w)),
        ("Z", "reversed cuts", lambda a, c, w: (c, a, w)),
        ("C", "unknown cut", lambda a, c, w: (Q(1, 3), c, w)),
        ("s", "signed weight", lambda a, c, w: (a, c, -w)),
        ("b", "excessive size charge", lambda a, c, w: (a, c, 2*w+2)),
    ]:
        bad = [(k, *change(a, c, w)) if k == kind else (k, a, c, w)
               for k, a, c, w in rows]
        require(bad != rows, "missing test type", kind)
        reject(name, lambda: weigh(t, n, cuts, bad, 0))

    reject("negative predictor budget", lambda: allocate(-1, []))
    # The absolute value vanishes on an interior section although
    # it is strictly positive at every original vertex.
    tri = [(2, 0, 0), (2, 2, 0), (2, 0, 1)]
    begin()
    x = 2*h-1
    tent = hi(x, -x)
    for e in (tent, -lo(-x, x)):
        compiled = plan(e)
        require(all(lower(compiled, [p]*3)[0] > 0 for p in tri), "edge endpoints")
        reject("interior zero", lambda: verify(tri, compiled, limit=4))
        require(verify(tri, plan(e+Q(1, 100)), limit=12)[0] > 1, "positive offset")
    reject("zero at infinity", lambda: verify(tri, plan(h), limit=2))
    print("Negative controls and positive bisection controls passed.")


EXPECTED = ((3257, 17), (3732, 22), (3691, 17), (2830, 16), (1699, 13), (1978, 16))


def attachment(cases):
    """Rebuild the integer inputs and the six statements from the TSV."""
    data = ["import Columns", "", "-- Rebuilt from the two tables by verify.py.",
            "namespace Sampling", ""]
    tests = ["import Inputs", "", "namespace Sampling", "",
             "set_option maxHeartbeats 12000000", ""]
    previous = Q(0)
    for i, (t, n, cuts, rows) in enumerate(cases, 1):
        values = [t, n, *cuts]
        entries = []
        special = {}
        for k, a, c2, weight in rows:
            values.extend((weight, c2))
            if k in ("b", "s"):
                special[k] = weight
                continue
            lam = r = th = y = rise = Q(0)
            if k == "C":
                lam = 2*(a-n)/P
                r = (2*A+a+cuts[-1])/(2*a)
                w = 2*r*r + r - 1 + 2*r*lam
                th = 2*r*lam**2/(w*(2-lam))
                y = (1+th)*(1-lam)
                rise = 2*th*(1-lam)/lam-y
                values.extend((lam, r, th, y, rise))
            if k == "T":
                lam = (2-c2)/(3-c2)
                r = min(a+(1-c2)*(A-t-2*n), a/c2)
                values.extend((lam, r))
            entries.append((k, (a, c2, weight, lam, r, th, y, rise)))
        unit = lcm(10**7, *(x.denominator for x in values))

        def exact(x, multiple=unit):
            v = x*multiple
            require(v.denominator == 1, "nonintegral data", v)
            return str(v.numerator)

        def block(seq):
            return "[\n    " + ",\n    ".join(seq) + "]"

        data.extend([
            f"def col{i} : Column where",
            f"  unit := {unit}",
            f"  n := {exact(n)}",
            f"  t := {exact(t)}",
            f"  top := {exact(cuts[-1])}",
            "  cuts := " + block(map(exact, cuts)),
            "  b := " + exact(special["b"]),
            "  s := " + exact(special["s"]),
            "  rows := " + block("⟨." + k + ", " + ", ".join(map(exact, row)) + "⟩"
                                  for k, row in entries),
            ""
        ])
        args = f"{exact(previous, 1000)} {exact(n, 1000)} {exact(t, 100000)}"
        tests.extend([
            f"theorem column_{i} : col{i}.Pass {args} := by",
            f"  refine Column.assemble col{i} ?_ ?_ ?_",
            "  · decide +kernel",
            "  · decide +kernel",
            "  · decide +kernel",
            "",
            f"#print axioms column_{i}",
            ""
        ])
        previous = n
    for name, lines in (("Inputs.lean", data), ("Totals.lean", tests)):
        yield name, "\n".join(lines + ["end Sampling", ""])


def main():
    cases = read_cases()
    last_column()
    print("Last column passed. Price excess", 7*A/6-2*Q(".95455"))
    previous = Q(0)
    checks = []
    for t, n, cuts, rows in cases:
        checks.append((t, n, cuts, weigh(t, n, cuts, rows, previous)))
        previous = n
    print("Cut, rank and coefficient comparisons passed.")
    controls(cases[0])
    for name, expected in attachment(cases):
        require((HERE/"lean"/name).read_bytes() == expected.encode(), "attachment", name)
    print("Lean data and statements match the exact input tables.")
    result = tuple(check_case(*args) for args in checks)
    require(result == EXPECTED, "counts differ from paper", result)
    print("All closed polygons passed. Total terminal triangles", sum(x for x, _ in result))


if __name__ == "__main__":
    main()
