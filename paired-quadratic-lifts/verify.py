"""Exact checks for Paired quadratic lifts, Python 3.9+ standard library.

The direct proof uses the finite tests in check_five and check_seven.
The second test below uses signed divided differences to rule out
all rectangle sequences with the forbidden first-coordinate sign.
This file uses no floating point arithmetic.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm, prod


class InvalidWitness(ValueError):
    pass


def require(ok, message):
    if not ok:
        raise InvalidWitness(message)


# Each row is (left endpoint of 324t, lower U, upper U).
# The very last entry of the table in the paper has two arcs.
FIVE = (
    (0, Q(5, 162), Q(1, 8)),
    (1, Q(1, 36), Q(1, 8)),
    (6, Q(7, 324), Q(37, 288)),
    (7, Q(1, 48), Q(7, 54)),
    (9, 0, Q(1, 6)),
    (24, 0, Q(13, 72)),
    (25, 0, Q(5, 27)),
    (27, 0, Q(61, 324)),
    (28, 0, Q(7, 36)),
    (33, 0, Q(67, 324)),
    (34, 0, Q(5, 24)),
    (36, 0, Q(1, 4)),
)
SEVEN = ((0, Q(3, 140), Q(9, 70)), (9, 0, Q(3, 16)), (27, 0, Q(1, 4)))
ARCS = ((Q(-1, 16), 0), (Q(3, 16), Q(1, 4)))


def rectangles(table):
    """Return half-open boxes with both coordinates in the original units."""
    breaks = [entry[0] for entry in table] + [81]
    require(breaks[0] == 0, "left endpoint")
    boxes = []
    for (left, lo, hi), right in zip(table, breaks[1:]):
        require(left < right and 0 <= lo < hi <= Q(1, 4), "ordinary row")
        boxes.append((Q(left, 324), Q(right, 324), lo, hi))
    boxes += [(Q(1, 4), Q(1, 3), lo, hi) for lo, hi in ARCS]
    return boxes


def area(table):
    return sum((x1 - x0) * (y1 - y0) for x0, x1, y0, y1 in rectangles(table))


def check_identities():
    # Each identity is linear in a real quadratic, so three monomials suffice.
    for d in range(3):
        a, b, c, e, f, g, h = (i**d for i in range(7))
        require(a + 3*c == 3*b + e and f + 3*c == b + 3*e, "five positions")
        require(8*b == 3*a - f + 6*c and 8*e == 3*f - a + 6*c, "odd sites")
        require(8*h == 3*b - 10*e + 15*g, "endpoint interpolation")
        require(4*(c+f) == b + g + 6*e, "interior interpolation")
    require(Q(3, 8) > Q(5, 16), "gap between the two high arcs")
    require(sum(abs(u) for u in (-1, 2, 0, -2, 1)) == 6, "third differences")


def check_five(table):
    rectangles(table)
    # The upper strip needs its enclosing interval only in the two-high test.
    rows = table + ((81, Q(-1, 16), Q(1, 4)),)
    endpoints = tuple(t for t, _, _ in rows) + (108,)
    pairs = triples = 0
    for (x, l, r), (y, s, t) in product(rows, repeat=2):
        if x + 3*y < 108:
            pairs += 1
            require(l + 3*s >= 0 and r + 3*t <= Q(3, 4), "two high sites")
    for i, j, k in product(range(len(table)), repeat=3):
        x, l, r = table[i]
        y, s, t = table[j]
        z, u, v = table[k]
        if z + 3*y >= 27 or endpoints[i+1] <= 3*z + 6*y:
            continue
        if 3*x + 6*y >= 216 + endpoints[k+1]:
            continue
        triples += 1
        require(r + 3*t + Q(3, 16) < 1, "one high site, W upper bound")
        require(3*l + 6*s >= v, "one high site, E lower bound")
        require(3*r + 6*t + Q(1, 2) <= 2 + u, "one high site, E upper bound")
    return pairs, triples


def check_seven(a, b):
    require(0 < a < b <= Q(3, 16), "short interval")
    require(Q(1, 4) + 3*b + Q(3, 16) < 1, "seven terms, W upper bound")
    require(6*a >= b, "seven terms, E lower bound")
    require(Q(3, 4) + 6*b + Q(1, 2) <= 2 + a, "seven terms, E upper bound")
    require(4*Q(3, 16) == Q(3, 4), "seven terms, two high sites")


def relation(indices):
    """Primitive integer multiples of the signed divided-difference weights."""
    den = [prod(i - j for j in indices if j != i) for i in indices]
    common = lcm(*den)
    w = [common // d for d in den]
    for d in range(3):
        require(sum(c * i**d for i, c in zip(indices, w)) == 0, "annihilator")
    return tuple(zip(indices, w))


def continuum(k, table, sign):
    """An extra exhaustive exclusion, independent of the two case analyses.

    The first coordinate has first third difference +1. The second
    coordinate has first third difference sign. Both intervals have
    width at most 1/3, so subtracting the respective signed odd-site
    offsets gives two real quadratics. Test necessary interval conditions
    on every quadruple ending at the newest position.
    """
    boxes = rectangles(table)
    scale = lcm(*(x.denominator for rect in boxes for x in rect))
    require(scale % 4 == 0, "quarter units")
    boxes = [tuple(int(scale*x) for x in r) for r in boxes]
    rules = []
    for h in range(k):
        at_h = []
        for triple in combinations(range(h), 3):
            row = relation(triple + (h,))
            shift = sum(c*(i % 2) for i, c in row) * (scale // 4)
            at_h.append((row, shift))
        rules.append(at_h)
    count = [0]*(k+1)

    def visit(path):
        h = len(path)
        if h:
            for row, shift in rules[h-1]:
                for start, target in ((0, shift), (2, sign*shift)):
                    lo = hi = 0
                    for i, c in row:
                        box = boxes[path[i]]
                        lo += c*box[start + (c < 0)]
                        hi += c*box[start + (c > 0)]
                    # Both signs occur, so both extrema use an open upper end.
                    if not lo < target < hi:
                        return False
        count[h] += 1
        if h == k:
            return True
        return any(visit(path + (j,)) for j in range(len(boxes)))

    found = visit(())
    return found, count


def log_unit(x, terms=24):
    """Natural log on [1,2], with a geometric majorant for the tail."""
    require(1 <= x <= 2, "log normalization")
    z = Q(x-1, x+1)
    lo = 2*sum(z**(2*j+1)/(2*j+1) for j in range(terms))
    tail = 2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
    return lo, lo + tail


def log2_bounds(x):
    require(x >= 1, "positive log required")
    e = 0
    while x > 2:
        x /= Q(2)
        e += 1
    lo, hi = log_unit(x)
    a, b = log_unit(Q(2))
    return e + lo/b, e + hi/a


def coefficient_cubes(first, gamma, block_area):
    a, b = log2_bounds(1/first)
    c, d = log2_bounds(1/block_area)
    return 54*gamma*a*c, 54*gamma*b*d


def decimal_cuberoot(lo, hi, digits=12):
    """Return strict decimal brackets, verifying them by cubing."""
    power = 10**digits
    a, b = 0, 8*power
    while b-a > 1:
        m = (a+b)//2
        if Q(m, power)**3 < lo:
            a = m
        else:
            b = m
    require(Q(a, power)**3 < lo <= hi < Q(b, power)**3, "decimal enclosure")
    return (f"{a//power}.{a%power:0{digits}d}", f"{b//power}.{b%power:0{digits}d}")


def controls():
    changes = ((0, 2, Q(1, 7)), (0, 1, 0), (5, 2, Q(3, 16)), (4, 0, 8), (11, 0, 35))
    for i, j, value in changes:
        altered = [list(row) for row in FIVE]
        altered[i][j] = value
        try:
            check_five(tuple(tuple(row) for row in altered))
        except InvalidWitness:
            continue
        raise InvalidWitness("missed five-term perturbation")
    for a, b in ((Q(1, 50), Q(9, 70)), (Q(3, 140), Q(13, 100))):
        try:
            check_seven(a, b)
        except InvalidWitness:
            continue
        raise InvalidWitness("missed seven-term perturbation")
    # A concrete control when every ordinary strip is widened to [0,1/4).
    # t alternates 0,1/4. U is constant 3/16 in the relaxed support.
    for k, table in ((5, FIVE), (7, SEVEN)):
        wide = tuple((d, 0, Q(1, 4)) for d, _, _ in table)
        for i in range(k):
            x, y = Q(i % 2, 4), Q(3, 16)
            require(any(a <= x < b and c <= y < d for a, b, c, d in rectangles(wide)),
                    "relaxed control outside support")
        require(continuum(k, wide, 0)[0], "relaxed control missed by interval test")
    print("Controls passed, 5 five-term changes, 2 seven-term changes, 2 relaxed examples")


def main():
    check_identities()
    print("Interpolation and common bounds passed")
    counts = check_five(FIVE)
    require(counts == (102, 85), "itinerary counts")
    print("Five terms, 102 two-high pairs and 85 one-high triples passed")
    check_seven(*SEVEN[0][1:])
    print("Seven-term interval bounds passed")
    for k, table, exact, prior, first, gamma in (
        (5, FIVE, Q(1955, 31104), Q(1, 4), Q(2, 3), Q(1)),
        (7, SEVEN, Q(11, 168), Q(23, 90), Q(3, 4), Q(2, 3)),
    ):
        size = area(table)
        require(size == exact and size > prior**2, "strict area improvement")
        print(f"k={k} area {size}, excess {size-prior**2}")
        for s in (-1, 0, 1):
            hit, counts = continuum(k, table, s)
            require(not hit, "a rectangle itinerary survived")
            print(f"  sign {s:+d}, surviving prefixes by length 0..{k} {counts}")
        old = coefficient_cubes(first, gamma, prior**2)
        new = coefficient_cubes(first, gamma, size)
        require(new[1] < old[0], "coefficient comparison")
        for name, bounds in (("prior", old), ("paired", new)):
            lo, hi = decimal_cuberoot(*bounds)
            print(f"  {name} coefficient in ({lo}, {hi})")
    print("Six terms follow from five by inclusion")
    controls()
    print("All finite checks passed")


if __name__ == "__main__":
    main()
