"""Exact checks for Histogram entropy and three-term arithmetic progressions.

Python 3.9+, standard library. The analytic entropy estimates and the
reduction to the integer theorem are proved in the text.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def reject(label, test):
    try:
        test()
    except AssertionError as exc:
        require(exc.args == (label,), "unrelated rejection")
        print("  rejected", label)
        return
    raise AssertionError("undetected change: " + label)


def parameters(row=F(3, 20), rarity=F(13, 10), eps=F(1, 100),
               threshold=F(12, 7), slack=F(1, 8)):
    nu, r0, rank, v = F(1, 7), F(6, 5), F(17, 10), 1
    lo, hi = F(8, 5), F(161, 100)
    require(1-threshold/2 == nu, "multiplicity at limiting rank")
    require(1/(2+threshold) == F(7, 26) > 1/F("3.7227"),
            "open exponent range")
    require(1 < r0 < rank < threshold < 2 and rank+nu < 2, "rank reserves")
    require(1+2*nu < lo < hi < rank, "contact interval")
    require(nu < row, "row exponent")
    require(v+row < lo-2*nu, "short blocks")
    require(v+row < rarity < lo-nu, "rarity exponent")
    require(0 < eps < row, "intermediate scale")
    require(v+3*row+eps+2*eps < rank, "refresh rank")
    # Coefficients after subtracting 2 + slack eta from the product
    # (2+3 eta/4)(1-3 eta/64). On 0<eta<1, margin/eta
    # is bounded below by the smaller of its two endpoint values.
    linear = F(3, 4) - F(6, 64) - slack
    quadratic = -F(3, 4)*F(3, 64)
    require(min(linear, linear+quadratic) > 0, "positive margin")
    require((linear, quadratic) == (F(136, 256), -F(9, 256)), "margin identity")
    # (1+eta/4)(1-eta) = 1-3 eta/4-eta^2/4 < 36/35.
    require(1 < F(36, 35) and 1-F(1, 4) == F(3, 4), "physical interval")
    return row-nu, lo-2*nu-v-row, rank-v-3*row-3*eps, linear+quadratic


def subsets(word):
    word = sorted(word)
    for r in range(len(word)+1):
        for elems in combinations(word, r):
            yield frozenset(elems)


def log_vector(terms):
    """Write a rational linear combination of logs in the basis log(prime)."""
    coeffs = Counter()
    for weight, arg in terms:
        require(arg > 0, "log support")
        for n, sign in ((arg.numerator, 1), (arg.denominator, -1)):
            p = 2
            while p*p <= n:
                while n % p == 0:
                    coeffs[p] += sign*weight
                    n //= p
                p += 1
            if n > 1:
                coeffs[n] += sign*weight
    return {p: a for p, a in coeffs.items() if a}


def example(dim, deficient, drop_entropy=False, tilt=False, wrong_mean=False):
    """Synthesize a leaf optimum from exact active constraints.

    q is a product law before removing some empty mass in the deficient
    case. All nonempty constraints are tight. Generate p from q and r,
    then check stationarity, conditional sampling, and both log prices.
    """
    alphabet = range(dim)
    words = list(subsets(alphabet))
    cap = [F(1, i+3) for i in alphabet]
    weights = {i: prod((cap[j] for j in i), start=F(1)) for i in words}
    q = {z: prod(cap[j] if j in z else 1-cap[j] for j in alphabet)
         for z in words}
    empty = frozenset()
    if deficient:
        q[empty] /= 2
    raw = {i: (index+1 if i or not deficient else 0)
           for index, i in enumerate(words)}
    r = {i: F(a, sum(raw.values())) for i, a in raw.items()}
    S = {z: sum(r[i]/weights[i] for i in subsets(z)) for z in words}
    p = {z: q[z]*S[z] for z in words if S[z]}
    require(sum(p.values()) == sum(r.values()) == 1, "normalization")
    # q=p/S on the support, and is taken to be zero elsewhere.
    q = {z: p[z]/S[z] for z in p}
    if tilt:
        q[words[-1]] *= 2
    masses = {i: sum(x for z, x in q.items() if i <= z) for i in words}
    for i in words:
        require(masses[i] <= weights[i], "product cap")
        require(not r[i] or masses[i] == weights[i], "complementary slackness")
    require((sum(q.values()) < 1) == deficient, "deficient case")

    law = Counter()
    identity = []
    for z, pz in p.items():
        posterior = {i: r[i]/weights[i]/S[z] for i in subsets(z) if r[i]}
        require(sum(posterior.values()) == 1, "posterior sum")
        identity.append((pz, S[z]))
        for i, a in posterior.items():
            law[i] += pz*a
            if not drop_entropy:
                identity.append((pz*a, a))
    for i, mass in r.items():
        require(law[i] == mass, "choice marginal")
        if mass:
            identity.append((mass, weights[i]/mass))
    require(not log_vector(identity), "leaf entropy term")

    # Evaluate the noise-averaged planted likelihood in two ways.
    factor = F(3, 11)
    means = [x/factor for x in cap]
    for w in words:
        direct = sum(q[z]*prod(1+1/means[j] for j in w & z) for z in q)
        expansion = sum(masses[i]/prod((means[j] for j in i), start=F(1))
                        for i in subsets(w))
        require(direct == expansion, "overlap expansion")
        bound = (1+(factor/2 if wrong_mean else factor))**len(w)
        require(expansion <= bound, "noise comparison")
    return len(words)


def reverse_counts(omit=False):
    """Model a left subtree with old, intermediate and exhausted names.

    Type i consumes children indexed by parents[i]. An ordinary creation
    also records its target. Enumerate valid rows, then superpose three.
    """
    parents = {2: (0,), 3: (), 4: (1, 2), 5: (3, 4), 6: (2, 3)}
    sequences = ((0, 2), (1, 3), (0, 1, 2, 4), (0, 1, 2, 3, 4, 5),
                 (0, 2, 3, 6), (0, 1, 2, 3, 6), (0, 1), ())
    samples = []
    for seq in sequences:
        live = set()
        for i in seq:
            kids = set(parents.get(i, ()))
            require(kids <= live and i not in live, "legal construction")
            live.difference_update(kids)
            live.add(i)
        samples.append((seq, live))
    tested = 0
    for rows in product(samples, repeat=3):
        created = Counter(i for seq, _ in rows for i in seq)
        live = Counter(i for _, z in rows for i in z)
        for noise in ((0,)*7, (2, 0, 1, 1, 2, 3, 0)):
            reconstructed = Counter()
            for i in reversed(range(7)):
                used = sum(reconstructed[j] for j in parents
                           if i in parents[j] and not (omit and j == 4))
                total = live[i]+noise[i]+used
                require(total == created[i]+noise[i], "consumption accounting")
                # Side information supplies the clean birth count here.
                reconstructed[i] = created[i]
            tested += 1
    return tested


def main():
    gaps = parameters()
    print("Integer exponent threshold 7/26 (open), cost 26/7 + epsilon")
    print("Row, short-block and rank reserves:", *gaps[:3])
    print("Lower bound for the margin divided by eta:", gaps[3])
    n = sum(example(k, d) for k in range(1, 6) for d in (False, True))
    print("10 leaf laws with", n, "planted-row checks")
    print("Exact mark marginals, entropy identity and overlap bounds passed")
    print(reverse_counts(), "reverse count checks passed")
    print("Negative controls")
    reject("multiplicity at limiting rank", lambda: parameters(threshold=F(17, 10)))
    reject("row exponent", lambda: parameters(row=F(1, 7)))
    reject("rarity exponent", lambda: parameters(rarity=F(23, 20)))
    reject("refresh rank", lambda: parameters(eps=F(1, 10)))
    reject("positive margin", lambda: parameters(slack=F(3, 4)))
    reject("product cap", lambda: example(3, True, tilt=True))
    reject("leaf entropy term", lambda: example(3, False, drop_entropy=True))
    reject("noise comparison", lambda: example(3, False, wrong_mean=True))
    reject("consumption accounting", lambda: reverse_counts(omit=True))
    print("All exact checks passed. Analytic assertions are outside this verifier.")


if __name__ == "__main__":
    main()
