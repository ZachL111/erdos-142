"""Finite checks of the two-thirds alphabet and the integer lift (Python 3.9+)."""
from collections import defaultdict
from itertools import product
from math import log2


def affine(v):
    return all(b - a == v[1] - v[0] for a, b in zip(v, v[1:]))


def circle():
    count = bad = 0
    for Q in range(3, 121):
        for start, step in product(range(Q), repeat=2):
            x = [(start + step * i) % Q for i in range(5)]
            x = [u if 2*u < Q else u - Q for u in x]
            if not all(-Q <= 3*u < Q and u != 0 for u in x):
                continue
            count += 1
            gap = min(map(abs, x))  # largest compatible scaled eta
            defect = abs(x[0]) + abs(x[4]) - 2*abs(x[2])
            assert defect >= 0
            if not affine([(2*u) % Q for u in x]):
                assert defect >= 2*gap
                bad += 1
    assert count > bad > 0
    print(f"Circle, moduli 3..120: {count} rows, {bad} failed lifts detected.")


def integer_lift(q, d):
    assert q % 2 == 1 and q >= d**2
    digits = [b for b in range(q) if
              (10*d*b >= q and 3*(b+1) <= q) or
              (3*b >= 2*q and 10*d*(b+1) <= (10*d-1)*q)]
    Q = q**d
    bins = defaultdict(set)
    seen = set()
    for word in product(digits, repeat=d):
        n = sum(b*q**j for j, b in enumerate(word))
        prefixes = [(n % q**j) * (Q // q**j) for j in range(1, d+1)]
        w = sum(min(x, Q-x) for x in prefixes)
        bins[(10*d*w) // Q].add(n)
        assert (2*n) % Q not in seen
        seen.add((2*n) % Q)
    count = 0
    for family in bins.values():
        for a, b in product(family, repeat=2):
            if b <= a or (b-a) % 4:
                continue
            row = [a+i*((b-a)//4) for i in range(5)]
            if not family.issuperset(row):
                continue
            count += 1
            energies = [0]*5
            for j in range(d):
                assert affine([(2*n) % (q**(j+1)) for n in row])
                v = [((2*n)//(q**j)) % q for n in row]
                assert affine(v)
                energies = [e + x*x for e, x in zip(energies, v)]
            seconds = [x - 2*y + z for x, y, z in zip(
                energies, energies[1:], energies[2:])]
            assert min(seconds) > 0 and len(set(seconds)) == 1
    print(f"q={q}, d={d}: {len(seen)} words, {len(bins)} bins, {count} positive-step progressions checked.")
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled. Omit -O.")
    circle()
    assert sum(integer_lift(q,d) for q,d in [(15,3),(27,3),(45,2)]) > 0
    # Decimal comparisons below are for display only.
    for x in (5/3, 3/2):
        print(f"Binary coefficient for alphabet {1/x:.8f} = {6*log2(x)**(1/3):.10f}")
    print("PASS")
