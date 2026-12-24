#!/usr/bin/env python3
"""Exact checks for Projected sums and three-term progressions.

Run python3 -I -B verify.py in a stock Python 3.10 or newer installation.
The two tables use exact decimals. No floating point operations or optimizer
are used. The last section below is a finite covering of an unbounded domain.
"""

from fractions import Fraction as Q
from math import gcd, lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
A = Q("1.657")
P = 3*A/2
EPS = Q("0.0000001")
GAP = Q(1, 4000)
JOINT = Q(".35")
SMALL = Q("1.5")
MASK = Q("1.92")
PAIR = Q("1.654")
COLUMNS = tuple(zip(
    map(Q, ".001 .002 .004 .008 .014 .020 .027 .034".split()),
    map(Q, "1.00001 .99905 .99805 .99605 .99205 .98605 .98005 .97305".split())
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
    for n, kind, a, second, weight in read_table("weights.tsv", "n type a second weight"):
        require(Q(n) in data, "unknown column", n)
        data[Q(n)][2].append((kind, Q(a), Q(second), Q(weight)))
    return [(t, n, cuts, rows) for n, (t, cuts, rows) in data.items()]


def common(t, n, previous):
    base = 2*A-t-EPS
    require(t > 1-previous and previous < n, "coverage", t, n)
    require(2*n < JOINT < base-t and (base-t)/2 > n, "marginals", n)
    require(Q("1.30")+n < Q("1.64") < A, "aggregate", n)
    require(Q("1.22")+2*Q(".172") < Q("1.60") < Q("1.61") < Q("1.64"),
            "contact ranks")
    require(1+Q(".18") < Q("1.22"), "auxiliary degree")
    require(1-A/2 < Q(".172") < Q(".18") and Q("1.64") + Q(".172") < 2,
            "support and rank")
    return max(0, 3*A-2*base)


def last_column():
    t, n, a = Q(".96605"), Q(".172"), A/3
    cap = common(t, n, COLUMNS[-1][0])
    require(a/2 > n and a-n > cap and a+n < 1, "last return")
    require((A+a)/2+n < SMALL < A and Q("2.05") < A+a, "last rank")
    require(7*A/6-2*t > Q(".001"), "last price")


def check_grid(t, n, cuts, previous):
    cap = common(t, n, previous)
    require(len(cuts) >= 2 and tuple(sorted(set(cuts))) == cuts and cuts[0] == Q(".43"), "cuts", n)
    first, S = cuts[0], cuts[-1]
    require(0 < first < S and S+n < 1 and S+n < A/2, "largest power", n)
    require(A-t/2-n > max(Q("1.034"), t, S+n), "individual interpolation", n)
    require(t+2*JOINT+n < A+first and first-n > cap, "first list", n)
    require((A+S)/2+n < SMALL and A/2+S+n < PAIR < A < MASK < A+first,
            "mask and root comparisons", n)
    require((A-S)/2 > Q("5.5")*n and 2*first-S/2 > 3*n, "one and two matches", n)
    require((A+(S+Q(".005"))/2)/2+n < SMALL, "erased block", n)
    return cap


def check_T(a, n, t, S, cap):
    xi = A+a-n
    R, r0 = xi-n, A+a-1
    u, j0 = A-t+a-2*n, t-a+2*n
    require(xi > Q("2.055") and a-n > cap and R > A+S/2, "high cap", a)
    require(R < 2*(xi-S) and xi-R/2-n > max(xi-a, r0)/2 > 0, "histories", a)
    require(xi-S > r0 and 2*n < 1 and a > 2*n+S/2, "stages", a)
    require(max(t, a+n) < u < A and j0 > S-a, "individual chord", a)
    require(2*A-t-a-3*n > 2*j0, "center bonus", a)
    require(0 < 1-(a+n)/u < 1, "interpolation weight", a)


def weigh(t, n, cuts, rows, previous):
    """Unscaled row entries are preserved for the Lean attachment."""
    S = cuts[-1]
    cap = check_grid(t, n, cuts, previous)
    for key in ("b", "s", "O"):
        require(sum(k == key for k, *_ in rows) == 1, "multiplicity", key)
    mass = sum(w for k, _, _, w in rows if k in ("C", "T", "Z", "O"))
    require(mass > 0, "no test mass")
    b = s = V = Y = K = omitted = Q(0)
    entries = []
    for k, a, c2, raw in rows:
        require(k in ("C", "T", "Z", "O", "b", "s"), "row type", k)
        require(raw < 0 if k == "s" else raw > 0, "weight sign", k)
        require(a in cuts if k in ("C", "T", "Z") else a == 0, "first cut", k, a)
        require(c2 == 0 or k == "Z", "unexpected second cut", k)
        w = raw / mass
        if k == "b":
            b = w
        elif k == "s":
            s = w
        else:
            pars = ()
            if k == "C":
                lam = 2*(a-n)/P
                r = (A+(a+S)/2)/a
                th = lam*lam / ((r+Q(1, 2)-1/(2*r)+lam)*(2-lam))
                y = (1+th)*(1-lam)
                rise = (2*th/lam-1-th)*(1-lam)
                coeff = lam-(2-lam)*th
                require(1/r < lam < (1+1/r)/2 and (A+(a+S)/2)/2+n < SMALL,
                        "column projection", a)
                require(0 < coeff < 1 and rise < 0 < y+rise and 0 < 2*th/lam < 1,
                        "column coefficients", a)
                pars = (lam, th, y, rise)
                V += w*coeff
                Y += w*y
                K += w*y
            elif k == "T":
                check_T(a, n, t, S, cap)
                omitted += w/3
            elif k == "Z":
                require(c2 in cuts and Q(1, 2) < a < c2, "prefix", a, c2)
                V += w
            else:
                V += w/2
                Y += w/2
            entries.append((k, a, c2, w, pars))
    require(0 < b < Q(4, 3) and s < 0, "special coefficients", n)
    require(min(V+s-b, omitted-b/2, Y-s, K-s) > Q(".00004"),
            "global or omission coefficient", n)
    return b, s, V+s-b, entries


# Homogeneous expressions. The four inputs are (1, 1/B, g/B, d/B).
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


one, h, g, d = map(Expr, range(4))


def as_expr(x):
    return x if isinstance(x, Expr) else one*x


def begin():
    global nodes, keys
    nodes = {}
    keys = [None]*4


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


def active(t, n, cuts, j, params):
    """(Weighted active surplus minus GAP) / B, at j high cuts."""
    b, s, alpha, entries = params
    u = cuts[j-1] if j else Q(0)
    S = cuts[-1]
    v = cuts[j] if j < len(cuts) else S
    H = (A+u/2)*h
    D = pos(3*A*h+3*g-2)
    e = n*(h+g/(A-t/2-n))

    def empirical(a):
        X = 1-(a+n)*h-g
        R = (A+a-2*n)*h
        c = 1-(a+n)/(A-t+a-2*n)
        J = t-a+2*n
        phi = c/(1+c)

        def center(K, I):
            total = X+K*h
            bonus = lo((total+c*g)/2, ((1-phi)*X+K*h+phi*(g+I*h))/(2-phi))
            return lo(X, hi(total/2, bonus))

        paid = hi((1-t*h)/3, hi(2*X/3, center(A+a-1, J-n)))
        if u < a:
            return hi(paid, hi(X+n*h+D, X+c*g))
        low = hi(X+n*h+hi(D, (u-a)*h), X+(u-a)*h+c*g)
        paid = hi(paid, lo(R, lo(H-n*h+D, low)))
        if j < len(cuts):
            paid = hi(paid, lo(R, center(A+a-n-v, J)))
        return paid

    def supported(a, c2):
        if u < a:
            return 1-a*h-(1-a)*e
        step = lo(H+a*h/2, 1-max(c2, v)*h-(1-c2)*e)
        if u >= c2:
            step = lo(step, (A+(u+c2)/2-n)*h)
        if j == len(cuts):
            step = lo(step, 2*(1-e)/3)
        return pos(step-d)

    def column(a, lam, th, y, rise):
        if u < a:
            return 1+th/3-(1+th)*(a*h+g+pos(lam-2*(a-n)*h))
        return H+y*d+rise*pos(d-H-(a/2-Q(".00005"))*h)

    value = b*(3*t*h-1)/2-s*d+alpha*D-(2*t+GAP)*h
    for kind, a, c2, w, args in entries:
        if kind == "T":
            price = empirical(a)
        elif kind == "Z":
            price = supported(a, c2)
        elif kind == "C":
            price = column(a, *args)
        else:
            require(kind == "O", "unexpected price")
            price = A*h+hi(g, u*h/2)
        value += w*price
    return value



def plan(expr):
    """Push signs to the inputs and remove common positive factors.

    Code 0 adds. Code 1 takes a maximum, code -1 a minimum.
    """
    memo = {(i, s): i+(4 if s < 0 else 0) for i in range(4) for s in (1, -1)}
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
        a = memo[i, s] = len(code)+8
        code.append((how, ix, iy, abs(k), abs(m)))
        return a

    require(expr.coef != 0, "zero target")
    last = pull(expr.node, 1 if expr.coef > 0 else -1)
    return code, last, abs(expr.coef)


def lower(compiled, vertices):
    """Values of a single affine lower bound at the four vertices.

    A minimum can use lesser values separately at every vertex.
    At a maximum select one arm on the *whole* tetrahedron.
    """
    code, last, _ = compiled
    v = list(zip(*vertices))
    v.extend([tuple(-x for x in p) for p in v])
    for op, i, j, k, m in code:
        a, b, c, e = v[i]
        f, r, s, t = v[j]
        if op == 0:
            v.append((k*a+m*f, k*b+m*r, k*c+m*s, k*e+m*t))
        elif op < 0:
            v.append((min(k*a, m*f), min(k*b, m*r), min(k*c, m*s), min(k*e, m*t)))
        elif k*(a+b+c+e) >= m*(f+r+s+t):
            v.append((k*a, k*b, k*c, k*e))
        else:
            v.append((m*f, m*r, m*s, m*t))
    return v[last]


EDGES = [(j, i) for j in range(4) for i in range(j)]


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
            return 240*(p[1]-q[1])**2+40*(p[2]-q[2])**2+9*(p[3]-q[3])**2

        i, j = max(EDGES, key=length)
        mid = tuple(a+b for a, b in zip(points[i], points[j]))
        twice = [tuple(2*a for a in p) for p in points]
        for cut in (i, j):
            child = twice.copy()
            child[cut] = mid
            stack.append((child, dep+1))
    return leaves, deepest


def prism(a, b, c):
    den = lcm(*(x.denominator for p in (a, b, c) for x in p))

    def corner(p):
        x, y = p
        require(0 <= x and 0 <= y and (x*den)%1 == (y*den)%1 == 0, "vertex", p)
        return den, int(x*den), int(y*den), 0

    x, y, z = map(corner, (a, b, c))
    X, Y, Z = [p[:3]+(den,) for p in (x, y, z)]
    yield [x, y, z, Z]
    yield [x, y, Y, Z]
    yield [x, X, Y, Z]


def region(base, bottom):
    """Use both triangles even if one is degenerate."""
    require(bottom >= base > 0, "base", base, bottom)
    zero = Q(0)
    right = 1/bottom
    x, y = (zero, zero), (right, zero)
    z, w = (right, (1-base*right)/2), (zero, Q(1, 2))
    yield from prism(x, y, z)
    yield from prism(x, z, w)


def check_case(t, n, cuts, params):
    base = 2*A-t-EPS
    leaves = depth = 0
    for j in range(len(cuts)+1):
        begin()
        formula = plan(active(t, n, cuts, j, params))
        u = cuts[j-1] if j else Q(0)
        bottom = max(base, A+u-EPS)
        roots = list(region(base, bottom))
        require(len(roots) == 6, "initial tetrahedra")
        for tet in roots:
            count, level = verify(tet, formula)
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

    # The absolute value vanishes on an interior section although
    # it is strictly positive at every original vertex.
    tet = [(2, 0, 0, 0), (2, 2, 0, 0), (2, 0, 1, 0), (2, 0, 0, 1)]
    begin()
    x = 2*h-1
    tent = hi(x, -x)
    for e in (tent, -lo(-x, x)):
        compiled = plan(e)
        require(all(lower(compiled, [p]*4)[0] > 0 for p in tet), "edge endpoints")
        reject("interior zero", lambda: verify(tet, compiled, limit=4))
        require(verify(tet, plan(e+Q(1, 100)), limit=12)[0] > 1, "positive offset")
    reject("zero at infinity", lambda: verify(tet, plan(h), limit=2))
    print("Negative controls and positive bisection controls passed.")


EXPECTED = ((38483, 31), (23569, 29), (20135, 28), (16754, 26),
            (10074, 23), (7630, 18), (6239, 17), (4637, 17))


def attachment(cases):
    """Rebuild the integer inputs and the eight statements from the TSV."""
    data = ["import Columns", "", "-- Rebuilt from the two tables by verify.py.",
            "namespace Projected", ""]
    tests = ["import Inputs", "", "namespace Projected", "",
             "set_option maxHeartbeats 12000000", ""]
    previous = Q(0)
    for i, (t, n, cuts, rows) in enumerate(cases, 1):
        values = [t, n, *cuts]
        entries = []
        special = {}
        for k, a, c2, weight in rows:
            values.append(weight)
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
        yield name, "\n".join(lines + ["end Projected", ""])


def main():
    cases = read_cases()
    last_column()
    print("Last column passed. Price excess", 7*A/6-2*Q(".96605"))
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
    print("All closed prisms passed. Total terminal tetrahedra", sum(x for x, _ in result))


if __name__ == "__main__":
    main()
