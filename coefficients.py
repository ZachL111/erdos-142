"""Recalculate binary lower-bound coefficients in the comparison table.

No network or third-party libraries. The decimal figures are for comparison.
Each assertion about a construction depends on its proof.
"""
from decimal import Decimal as D, getcontext

getcontext().prec = 48
LOG2 = D(2).ln()


def loss(fraction):
    a, b = fraction
    return (D(b) / D(a)).ln() / LOG2


def coefficient(densities, terminal=(1, 1)):
    n = 1 + len(densities)
    product = D(2)**(n-1) * D(terminal[0]) / D(terminal[1])
    for rho in densities:
        product *= loss(rho)
    return n * (product.ln() / n).exp()


# Input fractions from Alexander Stephen Donahue's comparative table,
# pinned in COMPARISON.md. For k=3,4 this is the lower end of the
# reported volume bracket. Length four follows by inclusion.
reference = {
    3: [(58050965794, 10**11)],
    4: [(58050965794, 10**11)],
    5: [(3, 5), (1, 4)],
    6: [(3, 5), (1, 4)],
    7: [(9, 14), (1, 4)],
    8: [(31, 48), (13, 48)],
    9: [(2, 3), (13, 48), (1, 16)],
    10: [(107, 160), (13, 48), (1, 16)],
    11: [(163, 240), (13, 48), (1, 16)],
    12: [(491, 720), (53, 192), (1, 16)],
    13: [(199, 288), (53, 192), (1, 16)],
    14: [(1001, 1440), (53, 192), (1, 16)],
    15: [(67, 96), (53, 192), (1, 16)],
    16: [(57, 80), (19, 64), (1, 16)],
}


# Best certified inputs in this collection (periodic-lifts + tier-four-lifts + higher-k-lifts).
# Display inputs are exact fractions.
periodic = {
    5: ([(2, 3), (1, 4)], (1, 1)),
    6: ([(2, 3), (1, 4)], (1, 1)),
    7: ([(3, 4), (23, 90)], (2, 3)),
    8: ([(3, 4), (1, 3)], (1, 2)),
    9: ([(23, 30), (367, 1080), (1, 16)], (1, 1)),
    10: ([(4, 5), (31, 90), (3610141, 56620800)], (1, 1)),
    11: ([(4, 5), (377, 1080), (3923, 57600)], (4, 5)),
    12: ([(1441, 1800), (247, 700), (34217, 475200)], (4, 5)),
    13: ([(5, 6), (12559, 34650), (30629, 422400)], (2, 3)),
    14: ([(5, 6), (2059, 4800), (4657, 38000)], (2, 3)),
    15: ([(17, 20), (18911, 43200), (1191, 9500)], (4, 7)),
    16: ([(6, 7), (18911, 43200), (27658, 218625)], (1, 2)),
}


def here(k):
    if k in (3, 4):
        return coefficient([(58051852769, 10**11)])
    return coefficient(*periodic[k])


if __name__ == "__main__":
    print(" k   power       benchmark             here    decrease")
    for k, densities in reference.items():
        n = len(densities) + 1
        c = coefficient(densities)
        a = here(k)
        comparison = (
            f"{a:16.10f}  {100*(1-a/c):9.6f}%")
        print(f"{k:2}     1/{n}  {c:15.10f} {comparison}")
