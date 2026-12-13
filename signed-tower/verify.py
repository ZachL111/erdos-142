#!/usr/bin/env python3
"""Check the signed-displacement volume certificate using exact rationals.

Run with Python 3.9 or later. The only input is witness.txt alongside this file.
The row entries prescribe a continuous piecewise-linear function on each state.
See the manuscript for the passage from this finite calculation to all depths.
"""

from fractions import Fraction as Q
from hashlib import sha256
from math import ceil
from pathlib import Path


N = 32_000
LEFT, RIGHT = Q(-3, 8), Q(5, 8)
W, G, T, R = Q(271, 400), Q(-1, 6), Q(7, 1000), Q(27, 1000)
SLOPES = (Q(1), 1 - R)
SHIFT = -G * T / (2 * W)
RATE = Q(580_517, 1_000_000)
DIGEST = "3f34c65e578f7a1968203a4f238dcf487fe23076653844f511a3d028b20e7a83"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def node(j):
    return LEFT + Q(j, N)


def read_witness():
    data = Path(__file__).with_name("witness.txt").read_bytes()
    data = data.replace(b"\r\n", b"\n")
    require(sha256(data).hexdigest() == DIGEST, "Unexpected witness checksum")
    rows = [list(map(int, line.split())) for line in data.splitlines()]
    require(len(rows) == 2, "Expected two rows")
    for row in rows:
        require(len(row) == N + 1 and min(row) > 0, "Invalid row")
    return rows


class Interpolant:
    """Exact linear interpolation and primitive, including at the right edge."""

    def __init__(self, row):
        self.row = row
        self.prefix = [0]
        for x, y in zip(row, row[1:]):
            self.prefix.append(self.prefix[-1] + x + y)

    def locate(self, z):
        require(LEFT <= z <= RIGHT, f"Outside state interval at {z}")
        position = (z - LEFT) * N
        j = min(N - 1, int(position))
        return j, position - j

    def value(self, z):
        j, a = self.locate(z)
        return self.row[j] + a * (self.row[j + 1] - self.row[j])

    def primitive(self, z):
        j, a = self.locate(z)
        integral = self.prefix[j] + 2 * a * self.row[j]
        integral += a * a * (self.row[j + 1] - self.row[j])
        return integral / (2 * N)

    def integrate(self, start, end):
        require(start <= end, "Reversed integral")
        return self.primitive(end) - self.primitive(start)


def cutoff(slope):
    denominator = slope + G / (2 * W)
    require(denominator > 0, "Nonpositive crossing slope")
    crossing = (Q(1, 4) + T / (2 * W)) / denominator
    j = ceil(N * (crossing - LEFT))
    require(node(j - 1) < crossing <= node(j), "Wrong ceiling")
    require(0 < node(j) < Q(3, 8), "Cut outside prescribed range")
    return j


def inactive(f, slope, z):
    s = slope * z
    p = max(Q(0), min(s - Q(1, 4), -G * z / (2 * W)))
    a = G * z + 2 * W * p - W / 3
    b = a + W + 2 * W * min(0, s)
    e = -2 * a
    c = e - 4 * W * max(0, min(Q(1, 4), s))
    return f.integrate(a, b) / (2 * W) + f.integrate(c, e) / (4 * W)


def verify():
    require(RIGHT - LEFT == 1 and node(N) == RIGHT, "Mesh mismatch")
    require(0 < SHIFT < Q(1, 100), "Shift outside range")
    require(R * W / 3 + SHIFT < T, "Direct sign inequality failed")
    require((T - G * RIGHT) / (2 * W) < Q(1, 10), "Window bound failed")
    require(LEFT < -W / 3 - Q(1, 8) < 2 * W / 3 + Q(1, 8) < RIGHT,
            "State enclosure failed")
    require((4 + 16 + Q(49 + 16, 2)) / (2 * W) < 40,
            "Derivative bound failed")

    rows = read_witness()
    f = [Interpolant(row) for row in rows]
    cuts = [cutoff(slope) for slope in SLOPES]
    require(cuts == [21311, 21607], "Cutoff check failed")
    lip = N * max(abs(y - x) for x, y in zip(rows[0], rows[0][1:]))
    allowance = Q(5 * lip, N * N)
    active = 3 * f[1].integrate(-W / 3, 2 * W / 3) / (4 * W)
    minimum = None
    evaluations = 0
    for i, slope in enumerate(SLOPES):
        cut = node(cuts[i])
        points = {node(j) for j in range(N + 1)}
        points.update((Q(0), Q(1, 4) / slope,
                       Q(1, 4) / (slope + G / (2 * W))))
        for z in sorted(points):
            # Test both one-sided formulas at the discontinuity.
            values = []
            if z <= cut:
                values.append(inactive(f[0], slope, z))
            if z >= cut:
                values.append(active)
            for value in values:
                evaluations += 1
                ratio = (value - allowance) / f[i].value(z)
                require(ratio >= RATE, f"Rate failed at row {i}, z = {z}")
                if minimum is None or ratio < minimum[0]:
                    minimum = (ratio, i, z)

    # Upper geometric bound on the tail of -log(1-v).
    v = 1 - RATE
    log_bound = sum(v**j / j for j in range(1, 33))
    log_bound += v**33 / (33 * (1 - v))
    ceiling = Q(208_583_067, 100_000_000)
    require(8 * log_bound < ceiling**2, "Logarithm check failed")

    ratio, row, z = minimum
    print(f"Witness SHA-256  {DIGEST}")
    print(f"Subintervals per row  {N}")
    print(f"Cut indices  {cuts[0]} and {cuts[1]}")
    print(f"Smallest ordinate  {min(map(min, rows))}")
    print(f"First-row Lipschitz constant  {lip}")
    print(f"Interpolation allowance  {allowance}")
    print(f"Evaluations  {evaluations}")
    print(f"Minimum after allowance at row {row}, z = {z}")
    print(f"Minimum rounded down in trillionths  {int(ratio * 10**12)}")
    print(f"Certified rate  {RATE}")
    print(f"Natural-log coefficient strictly below  {ceiling}")
    print("PASS")


if __name__ == "__main__":
    verify()
