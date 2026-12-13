"""Exact finite checks for nine through thirteen quadratic samples.

The table uses upper caps U_p = 1/3 + s_p/24. The set J lists
residues r for which the high indices are just i = r modulo 3.
For other r the high indices are i != r modulo 3.
"""

from fractions import Fraction as Q
from itertools import combinations, product


def parameters():
    a, b = Q(-1, 8), Q(-1, 35)
    yield 9,  {1},    [1, 0, 0, a, 0, 0, 0, 0, 0], Q(583, 1728)
    yield 10, {1, 2}, [1, 1, Q(-1, 5), a, a, Q(-1, 20), 0, 0, 0], Q(49, 144)
    yield 11, {1, 2}, [1, 1, 0, a, a, 0, 0, 0, 0], Q(295, 864)
    yield 12, {1, 2}, [1, 1, 0, b, b, 0, 0, 0, 0], Q(647, 1890)
    yield 13, {1, 2}, [1, 1, 1, b, b, b, 0, 0, 0], Q(437, 1260)


def certificates(mask):
    """Return all patterns of two low and two high test positions."""
    high = [i for i, e in enumerate(mask) if e]
    low = [i for i, e in enumerate(mask) if not e]
    for left, right in combinations(low, 2):
        for i, j in product(high, repeat=2):
            if left < i < right and (j < left or j > right):
                c = (j - left) * (j - right)
                d = (i - left) * (right - i)
                yield i, j, c, d


def verify(k, single, caps, density):
    assert 0 < len(single) < 3 and len(caps) == 9
    assert max(caps) == 1 and min(caps) > -8
    assert sum(Q(1, 3) + Q(s, 24) for s in caps) == 9 * density
    n = 0
    for r in range(3):
        high = [int((i % 3 == r) == (r in single)) for i in range(k)]
        tests = list(certificates(high))
        for start in product(range(9), repeat=3):
            p = list(start)
            for i in range(k - 3):
                jump = high[i + 1] - high[i + 2]
                p.append((p[i] - 3*p[i+1] + 3*p[i+2] - jump) % 9)
            if not any(c*caps[p[i]] + d*caps[p[j]] <= 0
                       for i, j, c, d in tests):
                raise ArithmeticError((k, r, high, p))
            n += 1
    assert n == 3 * 9**3
    print(f"k={k} density={density} exclusions={n} PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization flags")
    for row in parameters():
        verify(*row)
