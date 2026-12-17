"""Exact finite tests for the eight-term symmetric quadratic lift.

Python 3.9 or later, standard library. The size of each test depends on
the eight positions, not on the large block dimension in the paper.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import factorial, gcd, lcm, prod

if not __debug__:
    raise RuntimeError("The checks require assertions. Run without -O.")

H = Q(1, 10**90)
TAU = H/10**7
M = 10**60
A = 10**10
LAMBDA = Q(1, 10**6)
N = 10**2000
R = 10**10
B = 4 + 4*R + R**2
S = (1, -2, 0, 1, 1, 0, -2, 1)
T = (0, 1, -3, 2, 2, -3, 1, 0)
E = tuple(x+y for x, y in zip(S, T))
BASE = (0, 0, 0, 0, 2, 0, 0, 2)
WORDS = tuple(
    tuple((x+a*i+b*i*(i-1)//2) % 4 for i, x in enumerate(BASE))
    for a, b in product(range(4), repeat=2)
)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def circuits():
    """Integer relations annihilating all real quadratics on quadruples."""
    rules = [[] for _ in range(8)]
    for indices in combinations(range(8), 4):
        den = [prod(i-k for k in indices if i != k) for i in indices]
        common = lcm(*den)
        coeff = tuple(common//d for d in den)
        for e in range(3):
            assert dot(coeff, (i**e for i in indices)) == 0
        rules[indices[-1]].append((indices, coeff, sum(max(c, 0) for c in coeff)))
    return rules


def prefixes(word):
    """Check possible lower endpoints in units of one quarter."""
    assert word[:3] == (0, 0, 0)
    rules = circuits()
    counts = [0]*9

    def visit(z):
        i = len(z)
        counts[i] += 1
        if i == 8:
            return
        expected = z[-3] - 3*z[-2] + 3*z[-1]
        # One third difference has absolute value at most 16/3.
        for u in range(expected-5, expected+6):
            if (u-word[i]) % 4:
                continue
            new = z+(u,)
            if all(3*abs(dot(w, (new[j] for j in row))) <= 4*bound
                   for row, w, bound in rules[i]):
                visit(new)

    visit((0, 0, 0))
    return counts[3:]


def blocked(labels):
    """True if some forbidden word is constant on each label class."""
    return any(len(set(zip(labels, w))) == len(set(labels)) for w in WORDS)


def radii(j):
    return tuple(abs(2*i-j)//2 for i in range(8))


def weights(j):
    return tuple(s*s if j % 2 == 0 else s*(s+1)//2
                 for s in range(8-(j+1)//2))


def aggregate(j, coeff):
    return tuple(sum(c for c, r in zip(coeff, radii(j)) if r == s)
                 for s in range(len(weights(j))))


def classify():
    """All equality patterns of x_i = a + bi + ci^2 + mask_i."""
    assert len(set(WORDS)) == 16
    assert all(tuple((v-w[-1]) % 4 for v in w[::-1]) in WORDS for w in WORDS)
    counts = prefixes(BASE)
    assert counts[-1] == 0
    assert prefixes((0,)*8)[-1] > 0  # control
    print("Admissible prefixes for the forbidden displacement, lengths 3..8", counts)

    positions = tuple(combinations(range(8), 2))
    assert blocked(tuple(range(8)))
    masks = [[0]*8]
    masks += [[v*3*(i % 2) for i in range(8)] for v in (-1, 1)]
    masks += [[v*4*(i % 3 == r) for i in range(8)]
              for r in range(3) for v in (-1, 1)]
    fits = set()
    intersections = 0
    for m in masks:
        # Each equality line in (b,c) has form b+jc=u.
        lines = {(i+k, Q(m[k]-m[i], i-k)) for i, k in positions}
        for j, u in lines:
            identity = tuple((i*i-j*i, m[i]+i*u) for i in range(8))
            if not blocked(identity):
                assert 4 <= j <= 10 and u == 0
                assert all(m[i] == m[j-i] for i in range(8) if 0 <= j-i < 8)
                assert all((identity[i] == identity[k]) == (i+k == j) for i, k in positions)
                fits.add((j, tuple(m)))
        for (j, u), (l, v) in combinations(lines, 2):
            if j == l:
                continue
            intersections += 1
            c = (u-v)/(j-l)
            b = u-j*c
            z = tuple(m[i]+i*(b+i*c) for i in range(8))
            if (b == c == 0) or max(z)-min(z) > Q(401, 100) or blocked(z):
                continue
            axes = [r for r in range(4, 11)
                    if all((z[i] == z[k]) == (i+k == r) for i, k in positions)]
            assert len(axes) == 1
            r = axes[0]
            assert b + r*c == 0
            assert all(m[i] == m[r-i] for i in range(8) if 0 <= r-i < 8)
            fits.add((r, tuple(m)))
    totals = [sum(a == j for a, _ in fits) for j in range(4, 11)]
    assert totals == [5, 3, 5, 3, 5, 3, 5]
    print("Line intersections checked", intersections)
    print("Surviving radial masks per axis 4..10", totals)

    counts = []
    for j in range(4, 8):
        pairs = [(i, j-i) for i in range((j+1)//2)]
        count = 0
        for flags in product(range(2), repeat=len(pairs)):
            p = list(range(8))
            for (i, k), same in zip(pairs, flags):
                if same:
                    p[k] = i
            if not blocked(p):
                count += 1
                assert gcd(*(k-i for (i, k), same in zip(pairs, flags) if same)) == (
                    1 if j % 2 else 2)
        counts.append(count)
    assert counts == [1, 3, 2, 9]
    print("Joint partitions satisfying the gcd test on axes 4..7", counts)


def intervals(j, shifts, closed=False):
    """Enumerate integer lifts by intersecting bounds on the radial slope."""
    w = weights(j)
    assert len(w) == len(shifts)
    assert all(0 <= x < 1 and x+Q(1, 3) <= 1 for x in shifts)

    def visit(v, lo, hi):
        s = len(v)
        if s == len(w):
            yield v
            return
        for k in range(-1, w[s]+1):
            x = shifts[s]+k
            left = max([lo]+[(x-t-Q(1, 3))/(w[s]-w[l]) for l, t in enumerate(v)])
            right = min([hi]+[(x-t+Q(1, 3))/(w[s]-w[l]) for l, t in enumerate(v)])
            if left < right or (closed and left == right):
                yield from visit(v+(x,), left, right)

    yield from visit((shifts[0],), Q(0), Q(1))


def phase_compatible(j, q):
    """The three reflected differences must be linear phases separately."""
    for f in range(3):
        b = [int(x == f) for x in q]
        if not any(all((2*(b[i]-b[j-i])-(2*i-j)*d) % 6 == 0 for i in range(j+1))
                   for d in range(6)):
            return False
    return True


def feasible_curvature(j, p, e):
    """Necessary open inequalities for y = -c/h in a+c(i-j/2)^2."""
    lower = (Q(0), Q(7, 5), Q(0))
    upper = (Q(1), Q(1), Q(-1, 2))
    lows, highs = [], []
    for i in range(8):
        for k in range(8):
            if e[i] or not e[k]:
                continue
            w = (i-k)*(i+k-j)
            rhs = upper[p[k]] - lower[p[i]]
            if w < 0:
                lows.append(rhs/w)
            elif w > 0:
                highs.append(rhs/w)
            elif rhs <= 0:
                return False
    assert lows and highs
    left, right = max(lows), min(highs)
    if left >= right:
        return False
    assert -10 < left < right < 10 and (right < 0 or left > 0)
    return True


def check_markers():
    bad = (Q(0), Q(0), Q(0), Q(0), Q(1, 2), Q(0))
    assert not list(intervals(4, bad, closed=True))
    assert list(intervals(4, (Q(0),)*6))  # control
    print("Axis 4 excluded by the half displacement at radius 4")
    for j in (5, 6, 7):
        q_words = set()
        marker_patterns = set()
        open_scores, closed_scores = set(), set()
        pre = 0
        for r, v in product(range(3), range(2)):
            e = tuple(int((i % 3 == r) == v) for i in range(8))
            if any(e[i] != e[j-i] for i in range(j+1)):
                continue
            for start in product(range(3), repeat=3):
                p = list(start)
                for i in range(5):
                    p.append((p[i]+e[i+2]-e[i+1]) % 3)
                if not feasible_curvature(j, p, e):
                    continue
                pre += 1
                q = tuple((x+y) % 3 for x, y in zip(p, e))
                if not phase_compatible(j, q):
                    continue
                assert all(q[i] == q[j-i] for i in range(j+1))
                shifts = tuple(Q(int(t == 2), 3) for t in q[(j+1)//2:])
                marker_patterns.add(tuple(int(3*x) for x in shifts))
                coeff = aggregate(j, E)
                scores = {-dot(coeff, x) for x in intervals(j, shifts)}
                assert scores
                q_words.add(q)
                open_scores |= scores
                closed_scores |= {-dot(coeff, x) for x in intervals(j, shifts, closed=True)}
        assert marker_patterns == {
            5: set(),
            6: {(0, 0, 1, 0, 0), (1, 0, 1, 1, 0)},
            7: {(a, b, 0, 1-a) for a, b in product(range(2), repeat=2)},
        }[j]
        assert pre == {5: 0, 6: 4, 7: 16}[j]
        assert len(q_words) == {5: 0, 6: 4, 7: 8}[j]
        assert open_scores == {5: set(), 6: {Q(-2, 3)}, 7: {-2, Q(-2, 3), 0}}[j]
        if j > 5:
            # Closing at the full width would permit a wrong-sign value.
            assert max(closed_scores) > 0
        print(f"Axis {j}, masks before markers {pre}, corrected words {len(q_words)}")
        print("  E(V) at strict width", tuple(map(str, sorted(open_scores))))
        print("  E(V) with closed endpoints", tuple(map(str, sorted(closed_scores))))


def kernel(j, coeff):
    w = weights(j)
    a = aggregate(j, coeff)
    assert sum(a) == dot(a, w) == 0
    return [sum(c*max(t-u, 0) for c, u in zip(a, w)) for t in w]


def radial_bound(j):
    """Integrate the worst possible contiguous middle interval."""
    eta = Q(1, 100000)
    u = Q(51, 50)
    v = u*(2+eta)/(2-eta)
    m = v-(1+u)*(1+eta)/(2-eta)
    assert (1+u)*(1+eta)+(m-v)*(2-eta) == 0
    assert -u*(2+eta)+v*(2-eta) == 0
    assert H < eta and 0 < m < 1 < u < v < 2
    assert 24*min(3-u, 3*m+v) - 192*LAMBDA*8/7 - Q(192, A) > 20
    w = weights(j)
    s, t = kernel(j, S), kernel(j, T)
    base = [a-u*b for a, b in zip(s, t)]
    delta = [(m-1)*a+(u+v)*b for a, b in zip(s, t)]
    acc = peak = worst = total = Q(0)
    for i in range(len(w)-1):
        width = w[i+1]-w[i]
        a, b = delta[i:i+2]
        total += width*(base[i]+base[i+1])/2
        # The antiderivative can turn at most once inside this segment.
        if a*b < 0:
            at_zero = acc + width*a*a/(2*(a-b))
            worst = min(worst, at_zero-peak)
            peak = max(peak, at_zero)
        acc += width*(a+b)/2
        worst = min(worst, acc-peak)
        peak = max(peak, acc)
    endpoints = {5: (Q(474, 101), 10), 6: (Q(381, 68), 16), 7: (Q(204, 101), 6)}
    left, right = endpoints[j]
    # Check the specific minimizing interval printed in the paper as well.
    attained = Q(0)
    for i in range(len(w)-1):
        l, r = max(w[i], left), min(w[i+1], right)
        if l < r:
            slope = (delta[i+1]-delta[i])/(w[i+1]-w[i])
            attained += (r-l)*(delta[i]+slope*(l+r-2*w[i])/2)
    assert attained == worst
    lower = total+worst
    assert lower == {5: Q(692970003, 504997475), 6: Q(976986054, 84999575),
                     7: Q(29670003, 504997475)}[j]
    assert lower > Q(1, 20)
    coeff = aggregate(j, E)
    assert coeff == {5: (0, 2, -2, -1, 1), 6: (3, 0, -4, 0, 1),
                     7: (6, -6, -2, 2)}[j]
    assert min(kernel(j, E)) >= 0
    square = dot(coeff, (r*r for r in w))
    assert square == (192 if j == 6 else 48)
    assert lower - LAMBDA*8*square/7 > Q(1, 25)
    print(f"Axis {j}, radial curvature bound {lower}")


def constants():
    for coeff, fourth in ((S, 144), (T, 48), (E, 192)):
        for d in range(4):
            assert dot(coeff, (i**d for i in range(8))) == 0
        assert dot(coeff, (i**4 for i in range(8))) == fourth
    for d in range(3):
        assert dot(E, ((i % 2)*i**d for i in range(8))) == 0
    assert aggregate(6, S)[1]+aggregate(6, S)[3] == 0
    assert sum(map(abs, E)) == 16
    assert Q(R, 4**8) > 8*(2+3*4002)
    assert (1+H/120-5*TAU)*(1-6*TAU)**3 > 1+H/1000
    assert 10**20 < B < 2*10**20
    assert Q(1, 10**110) < TAU and H < Q(1, 100)
    # Eight-dimensional perturbation of coincident cells.
    det = factorial(8)*10**8
    eps = Q(1, 10**1700)
    assert Q(10**30, N) < eps
    assert Q(80*10**30+1, N) < Q(1, 3*10**100*det)
    assert Q(1, 10**110)-2*eps > Q(16, 10**112)
    assert 10**6*M*eps < Q(1, 10**1500)
    # Dominance of the quadratic and kink terms after the taper.
    assert Q(16, 1000) < Q(1, 8)-H
    assert M*Q(1, 25)*Q(1, 1000)**2 > 16
    assert Q(1, 25)-Q(192, A) > Q(39, 1000)
    assert (M*LAMBDA/16-32)*TAU > Q(16*A, M)
    assert Q(2, 3)-10**6*M*H > Q(1, 2)
    assert M*Q(39, 1000)*Q(1, 10**112)**2 > Q(1, 10**200)
    assert (sum(map(abs, S))+sum(map(abs, T)))*Q(1, 10**210) < Q(1, 10**205)
    print("Moments, volume, coloring, projection and score margins passed")


def natural_log(k):
    z = Q(k-1, k+1)
    assert 0 < z <= Q(1, 2)
    lo = sum(2*z**i/i for i in range(1, 521, 2))
    return lo, lo+2*z**521/(521*(1-z*z))


def decimal_root(lo, hi):
    """Strict cube-root enclosure in adjacent units of 10^(-140)."""
    power = 10**140
    left, right = 0, 4*power
    while right-left > 1:
        mid = (left+right)//2
        if Q(mid, power)**3 < lo:
            left = mid
        else:
            right = mid
    assert Q(left, power)**3 < lo < hi < Q(right, power)**3
    return left, right


def coefficients():
    l2, u2 = natural_log(2)
    l3, u3 = natural_log(3)
    b, c = l3/u2, u3/l2
    x = H/1000
    dl, du = (x-x*x/2)/(B*u2), x/(B*l2)
    old = decimal_root(54*(2-c)*b, 54*(2-b)*c)
    new = decimal_root(54*(2-c)*(b-du), 54*(2-b)*(c-dl))
    left, right = old[0]-new[1], old[1]-new[0]
    assert 10**26 < left < right < 2*10**27
    assert (left, right) == (997396076632743362272816081, 997396076632743362272816083)
    print("Block dimension", B)
    print("Prior coefficient floor in units of 10^-140", old[0])
    print("New coefficient floor in units of 10^-140", new[0])
    print("Strict gap in units of 10^-140", left, "to", right)


def main():
    classify()
    check_markers()
    for j in (5, 6, 7):
        radial_bound(j)
    constants()
    coefficients()
    print("All finite tests and controls passed")


if __name__ == "__main__":
    main()
