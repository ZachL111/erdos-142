"""Check both finite certificates for Shorter lists. Python 3.10+, no solver.

No floating point arithmetic or optimizations supplied by an external library.
The derivation of the tests and the reduction to a finite problem are in the
paper. This program independently evaluates the resulting inequalities.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
A, S, J, EPS = F("1.702"), F(".65"), F(".26"), F("1e-7")
A0, P, H = A / 3, 3 * A / 2, 7 * A / 6
N, V, CAP, SIG = F(".004"), F(".1495"), 2 * EPS, F(".5") + EPS
SMALL = ("small", F("1.00001"), N, F(".00054"))
LARGE = ("large", F(".9965"), V, F(".00166"))
ZERO = F(0)


def require(test, name):
    if not test:
        raise ValueError(name)


def positive(x):
    return max(ZERO, x)


def down(x, places):
    scaled = x * 10**places
    v = scaled.numerator // scaled.denominator
    require(v >= 0, "negative minimum")
    return f"{v // 10**places}.{v % 10**places:0{places}d}"


def read_table(which):
    text = (HERE / f"weights-{which}.tsv").read_text(encoding="ascii")
    first, *lines = text.splitlines()
    require(first == "test\tscale\tmass\tu\tlambda\tq", "heading")
    entries = []
    for line in lines:
        typ, *numbers = line.split("\t")
        require(len(numbers) == 5 and typ in {"T", "P", "b", "M", "W", "C"},
                "fields")
        require(all(re.fullmatch(r"[0-9]+(?:\.[0-9]+)?", x) for x in numbers),
                "decimal input")
        entries.append((typ, *map(F, numbers)))
    return entries


@dataclass(frozen=True)
class Row:
    kind: str
    a: F
    mass: F
    u: F
    lam: F
    q: F
    theta: F
    alpha: F
    beta: F
    y: F
    z: F

    def flag(self, h):
        return h + self.a / 2 - (F(1, 20000) if self.kind == "C" else ZERO)

    def predictor(self, h, d):
        over = positive(d - self.flag(h))
        if self.kind == "M":
            over = min(h, over)
        return self.y * d + self.z * over

    def high(self, h, B):
        if self.kind != "W":
            return h
        return h - positive(self.theta * (2 * B / 3 - h)
                            - (1 + self.theta) * self.a / 2)

    def low(self, B, g):
        price = self.a + (1 - self.u) * g + positive(self.lam * B - 2 * self.a)
        bonus = self.beta * positive(2 * P - 2 * B - J / 2)
        return B + self.theta * B / 3 + (1 + self.theta) * (bonus - price)


def coefficients(entry, vmax, base):
    typ, a, m, u, lam, q = entry
    require(F(".46") <= a <= S, "scale")
    if typ == "C":
        require(u == lam == q == 0, "unused C fields")
        lam = 2 * a / P
        r = (A + (a + S) / 2) / a
        c = (r + 1) * (1 - 1 / (2 * r))
        require(1 / r < lam < (r + 1) / (2 * r), "projection interval")
        theta = lam**2 / ((c + lam) * (2 - lam))
        kappa = 2 * theta / lam
        beta = lam * J / P
        delta = beta * (1 - J / (4 * (P - base)))
        require(0 < kappa < 1 and 0 < delta < 1 - lam, "C parameters")
        alpha = lam - (2 - lam) * theta
        y = (1 + theta) * (1 - lam - delta)
        z = (kappa - 1 - theta) * (1 - lam)
        require(0 < theta < 1 and z < 0 < y, "C signs")
    else:
        require(0 < u < lam and lam + 2 * u < 1, "chord")
        require(0 < lam / (1 - u) < 1 and a / (1 - u) + vmax < 1,
                "short rank")
        beta = ZERO
        if typ == "M":
            require(q == 0, "unused M field")
            theta, alpha, y, z = ZERO, lam + u, 1 - lam - 2 * u, F(-1)
        else:
            require(typ == "W" and q.denominator == 1 and q >= 2, "moment")
            rho = 1 / q - F(1, 5000)
            require(0 < rho and rho + (1 - rho) / 10000 < 1 / q < lam - u,
                    "two moments")
            theta = rho / (1 - rho)
            alpha = (lam + u - 4 * rho / 3) / (1 - rho)
            y = -(lam + 2 * u) / (1 - rho)
            z = 1 / (1 - rho)
    require(alpha > 0, "row deficit")
    return Row(typ, a, m, u, lam, q, theta, alpha, beta, y, z)


def thresholds():
    eta = F(1, 100001)
    c0, c1 = 2 + eta / 8, 64 / eta
    require(1 - A / 2 < V and F("1.7") < A and F("1.7") + V < 2, "axes")
    require(1 - 1 / SMALL[1] == eta and
            1 - (1 - N) / LARGE[1] == F(1, 1993) > eta, "transfer")
    gap = (2 + 3 * eta / 4) * (1 - 3 * eta / 64) - c0
    require(gap == eta * (136 - 9 * eta) / 256 and gap > 0 and c0 < 3,
            "interval margin")
    require((2 + eta) * (1 - c0 / c1) > c0, "interval contradiction")
    require(1 / (2 + A) == F(500, 1851), "exponent")


class Table:
    def __init__(self, spec, data):
        name, t, vmax, self.margin = spec
        self.name, self.t, self.vmax = name, t, vmax
        self.base = base = 2 * A - t - EPS
        require(all(row[2] > 0 for row in data), "positive masses")
        tails = [row for row in data if row[0] in {"T", "P", "b"}]
        require(all(a == u == l == q == 0 for _, a, _, u, l, q in tails),
                "unused fields")
        tail = {row[0]: row[2] for row in tails}
        require(len(tails) == len(tail) and set(tail) ==
                ({"T", "P", "b"} if vmax == N else {"T", "b"}), "tail types")
        self.T, self.R, self.b = tail["T"], tail.get("P", ZERO), tail["b"]
        self.rows = [coefficients(row, vmax, base) for row in data if row not in tails]
        self.mass = sum(row[2] for row in data if row[0] != "b")
        self.scales = sorted({r.a for r in self.rows} | {S})
        self.alpha = sum(r.mass * r.alpha for r in self.rows) - self.b
        self.omit = ((self.T + self.R) / 3 - self.b / 2
                     - sum(2 * r.mass * r.theta / 3 for r in self.rows if r.kind == "W"))
        require(3 * self.b < 4 * self.mass and self.alpha > 0, "global deficit")
        require(self.omit > 0, "omission slope")
        require(0 < t < A < 2 and base > A + S and base > 2,
                "base range")
        require(0 < 2 * vmax < F(".30") < base - t and
                0 < J < 2 * (P - base), "exceptional slots")
        require(S + vmax < A / 2 < 1 and self.scales[0] - S / 2 > vmax,
                "sampling gaps")
        require((A + S) / 2 + vmax < F("1.5") < A and
                A / 2 + S + vmax < F("1.68") < A, "marginals")
        require(S < F(".8") < 1 - vmax and F("1.6") - t / 2 > 2 * vmax,
                "large alphabet")
        for a in self.scales + [A0]:
            require(a / 2 > vmax and t + F(".6") + vmax < A + a
                    and A + a > F("2.14"), "rank gaps")
            require(A + a - (A + a / 2) / F("1.99") > (A + S / 2) / 2 + vmax,
                    "resampling")
        E = (A + CAP - SIG * base) / (F(2, 3) - SIG)
        bt = t + 3 * H
        require(base < P - J / 4 < P < E < bt, "B breakpoints")
        require(base - A0 > (base - t) / 3, "T start")
        knots = [base, P - J / 4, P, E, bt]
        if self.R:
            bp = (3 * (H - N) / 2 + N + A0 + CAP - SIG * base) / (1 - SIG)
            require(vmax == N and A + A0 - N > F("2.14")
                    and F("1.30") + N < F("1.64") < A, "P range")
            require(P - J / 4 < P - N < P and E < bp < bt and
                    E / 3 + A - A0 < 3 * (H - N) / 2 + N, "P breakpoints")
            knots.extend((P - N, bp))
        self.knots = sorted(knots)

    def g(self, B):
        return min(CAP + SIG * (B - self.base), positive(2 * B / 3 - A))

    def cuts(self):
        return [ZERO] + self.scales


    def check_cut(self, s):
        h = A + s / 2
        high = [r for r in self.rows if r.a <= s]
        low = [r for r in self.rows if r.a > s]
        alpha = self.alpha + sum(r.mass * r.u for r in high if r.kind == "M")
        gslope = (3 * alpha - self.T - self.R -
                  sum(r.mass * (1 + r.theta) * (1 - r.u) for r in low))
        require(gslope > 0, "class slope")
        dknots = {ZERO}
        for r in high:
            dknots.add(r.flag(h))
            if r.kind == "M":
                dknots.add(r.flag(h) + h)

        def correction(d):
            return sum((r.mass * r.predictor(h, d) for r in high), ZERO)

        dslope = sum((r.mass * (r.y + (ZERO if r.kind == "M" else r.z))
                      for r in high), ZERO)
        require(dslope >= 0 and
                correction(max(dknots) + 1) - correction(max(dknots)) == dslope,
                "predictor slope")
        dip, d = min((correction(x), x) for x in dknots)
        bslope = (self.T / 3 + 2 * self.R * (1 - SIG) / 3 - self.b / 2
                  - sum(2 * r.mass * r.theta / 3 for r in high if r.kind == "W")
                  + sum(r.mass * (1 + r.theta / 3
                                  - (1 + r.theta) * ((1 - r.u) * SIG + r.lam))
                        for r in low))
        require(bslope >= 0, "alphabet slope")

        def gain(B):
            g = self.g(B)
            U = B - A0 - g
            val = dip + alpha * positive(3 * A + 3 * g - 2 * B)
            val += self.b * (3 * self.t - B) / 2 - self.mass * 2 * self.t
            val += self.T * max(min(H, U), (B - self.t) / 3)
            val += self.R * max(min(H - N, U), 2 * (U - N) / 3)
            val += sum(r.mass * r.low(B, g) for r in low)
            val += sum(r.mass * r.high(h, B) for r in high)
            return val

        val, B = min((gain(B), B) for B in self.knots)
        # Check the concavity shortcut against every unused hinge as well.
        hinges = {2 * r.a / r.lam for r in low}
        hinges.update(3 * (h + (1 + r.theta) * r.a / (2 * r.theta)) / 2
                      for r in high if r.kind == "W")
        for B2 in hinges:
            if B2 >= self.base:
                require(gain(B2) >= val, "extra hinge")
        end = max(hinges | {self.knots[-1]})
        require(gain(end + 1) - gain(end) == bslope, "eventual slope")
        require(val > self.mass * self.margin, "margin")
        return val / self.mass, s, B, self.g(B), d

    def check(self):
        return min(self.check_cut(s) for s in self.cuts())


def controls(small, large):
    """Wrong inputs must be rejected for the indicated reason."""
    def edit(data, kind, field, x):
        data = list(data)
        i = next(i for i, r in enumerate(data) if r[0] == kind)
        row = list(data[i])
        row[field] = F(x)
        data[i] = tuple(row)
        return data

    def reject(spec, data, reason):
        try:
            Table(spec, data).check()
        except ValueError as exc:
            if str(exc) != reason:
                raise
        else:
            raise ValueError("missed control " + reason)
        print("rejected:", reason)

    reject(SMALL, edit(small, "T", 2, 0), "positive masses")
    reject(SMALL, edit(small, "C", 4, "0.36"), "unused C fields")
    reject(SMALL, edit(small, "M", 3, 1), "chord")
    reject(LARGE, edit(large, "W", 5, "8.5"), "moment")
    reject(LARGE, edit(large, "W", 5, 2), "two moments")
    reject(LARGE, large + [next(r for r in small if r[0] == "P")], "tail types")
    reject(LARGE, edit(large, "b", 2, 2), "global deficit")
    reject(SMALL[:3] + (F(".00055"),), small, "margin")
    reject(LARGE[:3] + (F(".00167"),), large, "margin")


def lean_source(tab):
    """Recreate both the scaled input and a proof obligation for each cut."""
    from math import lcm
    name = tab.name
    mass_unit = 10**13
    witness = [(s, tab.check_cut(s)[-1]) for s in tab.cuts()]
    coords = tab.cuts() + tab.knots + [tab.g(B) for B in tab.knots]
    coords.extend(d for _, d in witness)
    for r in tab.rows:
        coords.extend([r.a / 2, r.u, r.lam, r.theta, r.alpha, r.beta, r.y, r.z])
    scale = lcm(60000000, *(x.denominator for x in coords))

    def whole(x):
        require(x.denominator == 1, "inexact scaling")
        return str(x.numerator)

    def scaled(x):
        return whole(scale * x)

    def mass(x):
        return whole(mass_unit * x)

    def row(r):
        fields = ["." + r.kind, scaled(r.a), mass(r.mass), scaled(r.u),
                  scaled(r.lam), whole(r.q)]
        values = [scaled(x) for x in (r.theta, r.alpha, r.beta, r.y, r.z)]
        return "    ⟨" + ", ".join(fields) + ",\n      " + ",\n      ".join(values) + "⟩"

    rows = ",\n".join(map(row, tab.rows))
    cuts = ",\n    ".join(map(scaled, tab.cuts()))
    inp = f"""import Tests

-- Reproduced from weights-{name}.tsv by verify.py.
namespace Shorter

def {name} : Table where
  S := {scale}
  small := {str(name == 'small').lower()}
  tail := {mass(tab.T)}
  pair := {mass(tab.R)}
  b := {mass(tab.b)}
  rows := [
{rows}]
  cuts := [
    {cuts}]

end Shorter
"""
    stem = name.capitalize()
    declarations = [f"import {stem}Data", "", "namespace Shorter",
                    "", "set_option maxHeartbeats 12000000", "",
                    f"theorem {name}_inputs : {name}.environment = true := by decide +kernel",
                    f"#print axioms {name}_inputs", ""]
    labels = []
    for index, (s, d) in enumerate(witness):
        label = f"{name}_{index + 1:02d}"
        labels.append(label)
        declarations.extend([
            f"-- Cut {s}",
            f"theorem {label} : {name}.Pass {scaled(s)} := by",
            f"  refine ⟨{scaled(d)}, ?_, ?_⟩",
            "  · decide +kernel"])
        for _ in range((len(tab.rows) - 1) // 6):
            declarations.extend(["  refine Table.splitRows _ _ ?_ ?_", "  · decide +kernel"])
        declarations.extend(["  decide +kernel", f"#print axioms {label}", ""])
    declarations.extend([f"theorem {name}_checked : {name}.environment = true ∧",
                         f"    ∀ s ∈ {name}.cuts, {name}.Pass s := by",
                         f"  refine ⟨{name}_inputs, ?_⟩"])
    for label in labels:
        declarations.append(f"  refine Table.consPass {label} ?_")
    declarations.extend(["  intro x hx", "  cases hx",
                         f"#print axioms {name}_checked", "", "end Shorter", ""])
    return {stem + "Data.lean": inp, stem + "Check.lean": "\n".join(declarations)}


def check_sources(tab, write):
    for name, src in lean_source(tab).items():
        path = HERE / "lean" / name
        if write:
            path.write_bytes(src.encode("utf8"))
        require(path.read_bytes() == src.encode("utf8"), "Lean source differs: " + name)
        print("matched:", name)


def main():
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write-lean", action="store_true",
                        help="regenerate the two Lean input and two obligation files")
    args = parser.parse_args()
    thresholds()
    small, large = read_table("small"), read_table("large")
    for spec, data in ((SMALL, small), (LARGE, large)):
        tab = Table(spec, data)
        val, s, B, g, d = tab.check()
        if spec == SMALL:
            bp = (25 * A / 12 - N / 2 + CAP - SIG * tab.base) / (1 - SIG)
            require(s == S and B == bp == F(702551502880303, 149999970000000)
                    and d == F("4.284") and down(val, 8) == "0.00054938",
                    "first minimum")
        else:
            require(s == F(".51") and B == P and d == 0 and down(val, 8) == "0.00166692",
                    "second minimum")
        print(spec[0], "threshold", tab.t, "cuts", len(tab.cuts()),
              "B points per cut", len(tab.knots))
        print("normalizer", tab.mass, "omission slope", tab.omit / tab.mass)
        print("minimizer (s, B, g, d):", s, B, g, d)
        print("minimum, rounded down:", down(val, 12), ">", tab.margin)
        check_sources(tab, args.write_lean)
    controls(small, large)
    print("PASS. Finite rational tests only. Exponent range 0 < beta < 500/1851.")


if __name__ == "__main__":
    main()
