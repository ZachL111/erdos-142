# A polylogarithmic bound on the constants in Rankin’s construction

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

[Overview and reading guide](README.md) · [Comparison with other constructions](../COMPARISON.md)

Write [N]={1,...,N}, and let r_k(N) be the largest cardinality of a subset of [N] containing no nonconstant k-term arithmetic progression. All logarithms are natural except where a base is displayed. Write ℓ_u=log(3u), ℓ=ℓ_k and 𝕋=ℝ/ℤ. Use rep for the representative in [−1/2,1/2) and ‖x‖ for distance to the nearest integer.

**Theorem 1.** There exist absolute constants C and A and positive c_k≤C ℓ^A such that for every fixed integer k≥3, writing n=ceil(log₂ k),

    r_k(N) ≥ N 2^{−(c_k+o(1))(log₂ N)^{1/n}}      as N→∞.                    (1)

The limit here is taken separately at each fixed k. The bound concerns the k-dependence of a lower-bound constant. A sharp asymptotic for r_k(N) remains open. In the same normalization O’Bryant’s comparison constant is n·2^{(n−1)/2}, of order k^{1/2+o(1)}. We make no claim to improve small numerical constants.

## Overview

Rankin’s induction uses a squared norm to double the degree D of the polynomials being excluded. We estimate the cost of one such step in bits per coordinate. The bound to aim for is

    κ_D ≪ (D²/k) ℓ^{C}       whenever 1≤D<k/2,

for an absolute C. The product over the stages D=1,2,4,...,2^{n−2} of the factors D²/k is at most 2^{−(n−1)}, giving (1) after optimizing the coordinate counts.

The hard point is converting a polynomial sequence modulo one to a real polynomial sequence of the same degree. We call this lifting. Each lifted coordinate will be an injective function of a residue modulo a large prime. We have two different constructions.

* Sections 1–6 give a cost of order (1+D²/k) times a power of ℓ. We construct short integer relations annihilating polynomial sequences modulo one. An integral determinant transfers their consequences to a recurrence with controlled periods. Divisibility at each prime then permits successive corrections of the real polynomial. This suffices for D above √k divided by a power of ℓ.
* Sections 7–11 give cost of order (D²/k) times a power of ℓ for the other D. We treat a long tuple of coordinates together. Random colorings leave only trajectories whose samples look rational with many common repetitions. A very fine partition by squared length forces the continuous error in this description to be arbitrarily small for fixed k. This permits one final multiplier clearing all remaining denominators. To justify the entropy cost of the colorings we prove approximation and counting results for polynomials whose pair differences are almost integral on an arbitrary partition of the samples.
* Section 12 combines the estimates. All restrictions on the growth of the number of coordinates or the least prime are compatible with first fixing k.

**Proposition 2.** For positive integers D and W satisfying

    ℓ_D^6 ≤ W ≤ D,       k ≥ C D W ℓ_D^{40},

there is an open set S⊂𝕋 consisting of finitely many intervals, and an integer m≥1, with

    log(1/|S|) ≪ (1+D/W) ℓ_D^7,         ‖mx‖<1/8  for x∈S.               (2)

For every real polynomial X of degree ≤D satisfying X(j) mod 1 ∈ S at 0≤j<k, there is a real polynomial P of degree ≤D with

    P(j) ≡ mX(j) mod 1 on all integers,
    P(j) = rep(mX(j)) for integers k/3 ≤ j ≤ 2k/3.                       (3)

## 1. Families of integer polynomials

Write E for forward shift on sequences, Δ=E−1, and ‖A‖₁ for the sum of the absolute coefficients of a polynomial A. Denote the d-th cyclotomic polynomial by Φ_d, its roots by Ω_d, and its degree by φ(d).

**Lemma 3.** For each u≥1 there is a finite family of monic integer polynomials Q, with constant term ±1 and order exactly u at 1, such that

    deg Q ≪ u² ℓ_u^6,     log ‖Q‖₁ ≪ ℓ_u^3,

and the monic gcd of the family is a product of cyclotomic polynomials.

*Proof.* For any a≥1 the pigeonhole principle gives a monic ternary polynomial T (coefficients in {−1,0,1}), constant term ±1, of degree ≤M=ceil(C₀a² ℓ_a) and order v at 1 with

    a ≤ v ≪ a ℓ_a.

Indeed the 2^{M+1} subsets of {0,...,M} have at most (M+2)^{a(a+1)/2} vectors of power sums of orders 0 through a−1, using x⁰=1. Take C₀ sufficiently large. Subtract the indicator polynomials of a collision, remove any monomial factor, and choose the sign. The falling factorial formula for derivatives gives the lower bound on v. For the upper bound, by the prime number theorem there is a prime p≍sqrt(M log(2M)) such that Φ_p does not divide T. On a dyadic interval with sufficiently large constant, the sum of p−1 exceeds M. Now the product of the values of T(z)/(z−1)^v over Ω_p is a nonzero integer by the norm formula. Thus p^v≤(M+1)^{p−1}, as needed.

Take all T(z^b), 1≤b≤ceil(C₁ ℓ_M^5). Their common roots are roots of unity. Otherwise let α be a common root which is not a root of unity. It is a nonzero algebraic integer. Its largest conjugate modulus H exceeds 1, since if H≤1 then the powers have bounded degree and bounded conjugates and hence only finitely many possible monic integer minimal polynomials. The largest conjugate modulus of α^b equals H^b since embeddings extend. Consequently the powers in this list have distinct minimal polynomials, all dividing T. Each contributes at least c/ℓ_M³ to logarithmic Mahler measure by Voutier's theorem [V, p. 83], which for degree e≥3 gives the lower bound (log log e/log e)^3/4. In degrees 1 and 2 the assertion follows by finiteness for measure ≤2 and the preceding argument for H. Here the Mahler measure of a monic polynomial is the product of max(1,|α|) over its roots with multiplicity. It is multiplicative, and Jensen's formula gives log M(T)≤log ‖T‖₁≤log(M+1), a contradiction for large C₁.

To make the total order exactly u start at remainder w=u. When floor(w/(C₂ ℓ_w)) is positive take this as a, with C₂ large enough that v≤w. Otherwise use T=z−1. Subtract v and repeat until zero. Each step removes at least c w/ℓ_u, so O(ℓ_u²) terms suffice. Take products of the resulting polynomials with independent dilation choices for every occurrence. Degrees sum to O(u² ℓ_u^6) by Σ a≤u (count units as a=1), and the log norms sum to O(ℓ_u³). The minimum multiplicity of each root is the sum of the separate minima, so the gcd is cyclotomic. For u=1 take only z−1. ∎

Use the decreasing list starting at D+1, replacing each t≥2 by

    s=t−max(1,floor(t/ℓ_t)),                                             (4)

and stopping at 1. Thus s≥t/2, and starting at any t there are O(ℓ_t²) remaining steps. Define two families backwards along this list. At t=1 use the singleton z−1 in both. Given the families at s, split t−s into blocks of W units and at most one smaller positive block. For a block of size u take the family of Lemma 3 in the first construction, and the single polynomial

    B[u](z)=∏_{i=1}^u (z^i−1)

in the second. Multiply the families at s by all independent choices of fresh factors. Write 𝒜_t for the first family, G_t for its monic gcd and B_t for the second, a single polynomial. Put

    w_t=min(t,W),         H_t=(t/w_t+ℓ_t²)ℓ_t³.

At t the total block size is t and the number of blocks is O(t/w_t+ℓ_t²). All blocks have size ≤w_t. Thus

    deg A ≪ t w_t ℓ_t^6,     log ‖A‖₁ ≪ H_t     (A∈𝒜_t),
    deg B_t ≤ t w_t,         B_t=∏_{d≤w_t} Φ_d^{m_d},   m_d≤t/d.           (5)

The root 1 has multiplicity exactly t in each polynomial. The bound H_t≪t is uniform. For t≤W this follows from ℓ_t^5≪t, and for t>W use W≥ℓ_D^6 and t≤D+1.

Write

    F_t=gcd(G_t,B_t)=(z−1)^t U_t,       U_1=1.

Then U_s divides U_t and for V=U_t/U_s,

    0≤log V(1)≪ t.                                                       (6)

Indeed, in taking the minimum of the multiplicities for G and B, the increase is at most the sum of their two increases. Thus V divides the product of the two fresh gcd cofactors after their factors z−1 are removed. The fresh B cofactor has value at 1 equal to a product of u!, with log at most (t−s)log t. For a block in the first family its gcd cofactor value divides the nonzero order-u Taylor coefficient at 1 of a member Q. This has modulus at most ‖Q‖₁ binom(deg Q,u)≤exp(O(u ℓ_u)). Sum over fresh blocks and use (4). Positivity follows from the values of Φ_d(1) for d>1.

## 2. A polynomial filter

The next lemma concerns the possibly very large product B_t. For each t write

    n_t=ceil(C₃ t w_t ℓ_t^{20}),

with C₃ an absolute constant chosen so that (5) gives deg A,deg B_t≤n_t/10. In this section put n=n_t, w=w_t.

**Lemma 4.** There is a polynomial R of degree ≤n such that

    log ‖R B_t‖₁ ≤ C₄ H_t,
    (1/φ(j)) Σ_{ζ∈Ω_j} log |R(ζ)| ≥ −C₄ H_t       for 1≤j≤n^3.           (7)

*Proof.* It suffices to consider large t. On any bounded range one may use R=1 and enlarge constants. Slightly displace the roots radially by putting

    δ_d= t (log n)^8/(dn),
    B_*(z)=∏_{d≤w} ∏_{ξ∈Ω_d} (1−exp(−δ_d) z/ξ)^{m_d},    J(z)=1/B_*(z).

For |u|=1 and 0<r<1, |1−u|≤r^{−1/2}|1−ru|. Consequently on the circle

    log |B_t/B_*| ≤ (1/2)Σ_{d≤w} φ(d)m_d δ_d ≪ t²(log n)^9/n ≪ H_t.        (8)

The overall sign in the factorization at d=1 is immaterial. Uniformly in θ we have

    S₀= sup |(d/dθ) log J(exp(iθ))| ≪ n/(log n)^6.                       (9)

In a dyadic block b≤d<2b the distinct primitive roots have angular spacing ≫1/b² by reduced fractions. Each multiplicity is ≤t/b. Since |1−exp(−δ+ix)|≫δ+|x| for 0≤δ≤1 and |x|≤π, the nearest root contributes O(n/(log n)^8) to the sum bounding the logarithmic derivative. The l-th closest after it contributes O(tb/l). Summing gives O(n/(log n)^7+tw log n), which implies (9).

We give the approximation step to ensure relative accuracy even where J is very small. Put h=ceil(log₂ n), and define nonnegative even trigonometric polynomials

    L_M(θ)=|M^{−1}Σ_{a=0}^{M−1} exp(iaθ)|²,
    K₀(θ)=∏_{M=2,4,...,2^h} L_M(θ)^{floor(n/(hM))}.

Then deg K₀≤n and ∫K₀≫1/n in normalized measure on [−π,π]. Indeed on |θ|≤1/(3n) each active sum has normalized modulus at least cos(M|θ|) and Σ floor(n/(hM))M²/n²=O(1). For |θ|≥C h/n choose a dyadic M in [4π/|θ|,8π/|θ|]. Its exponent is ≥c n|θ|/h, and L_M≤(π/(M|θ|))²≤1/16. Hence K₀≤exp(−c' n|θ|/h) in that range. Put K=K₀/∫K₀. Then ∫K(θ)(exp(S₀|θ|)−1)=o(1), by splitting at h³/n and using (9). Take R to be the convolution of J with K on the circle. As J is analytic on a neighborhood of the closed disk, R is an ordinary polynomial of degree ≤n. Integration of the logarithmic derivative gives

    |J(z exp(iθ))/J(z)−1| ≤ exp(S₀|θ|)−1        (|z|=1),

so R/J=1+o(1) uniformly. Equation (8), the bound on degree and the coefficient estimate by the circle maximum give the first inequality in (7).

It remains to upper bound the mean of log |B_*| at primitive j-th roots. For one block of size u, up to sign the contribution has log modulus

    Σ_{d≤u} floor(u/d) Σ_{e|d} μ(d/e) log |1−exp(−eδ_d) ζ^e|,

by Möbius inversion, where μ denotes the Möbius function. If j divides e replace the last log by log(eδ_d) with error O(eδ_d). Otherwise replace it by log |1−ζ^e|. The mean absolute error of this replacement is O(eδ_d ℓ_n²). In fact ζ^e ranges uniformly over primitive q-th roots, q=j/gcd(j,e)>1. The negative log change is bounded in magnitude by eδ_d/2 as in (8), the positive change by eδ_d/|1−ζ^e|. The average reciprocal distance is O((q/φ(q)) log(2q))=O(ℓ_n²), by summing over all nontrivial roots and using q/φ(q)≤1+log₂ q. The latter follows by ordering the distinct prime factors p_i≥i+1 and telescoping. Over all blocks the summed errors are

    ≪ ℓ_n² Σ_{d≤w} (t/d) δ_d Σ_{e|d} e
    ≪ t² ℓ_n^{12}/n ≪ H_t,                                               (10)

using Σ_{e|d} e≤d(1+log d).

For j not dividing e, the coefficient after summing over d collapses to 1 for e≤u, because Σ_{a≤u/e} floor(u/(ea))μ(a)=1. The mean log modulus is log Φ_q(1)/φ(q), equal to zero unless q is a prime power p^a, when Φ_q(1)=p. These values follow, for instance, by evaluating (z^q−1)/(z−1) at 1 and using induction. For p^a dividing j the number of e≤u with q=p^a is (u p^a/j)(1−1/p)+O(1), by writing e=(j/p^a)b with p not dividing b. This part therefore contributes

    ≤ (u/j)log j + O(log(2j))

since Σ_{a≥1}1/φ(p^a)=p/(p−1)²≤2.

For j dividing e put b=floor(u/j). The remaining sum is

    b log(jδ_j)+ Σ_{g≤b}floor(b/g)Λ(g) = b log(jδ_j)+log(b!)              (11)

when b≥1, and zero otherwise. Here Λ is the von Mangoldt function. To verify this set d=jg, e=ja. The sum over a|g is log(jδ_j) if g=1 and Σ_{a|g} μ(g/a)log a=Λ(g) otherwise. The factorial identity follows by summing over divisors. As u≤w, we have juδ_j=u t(log n)^8/n≤1 for large t. Hence (11) plus (u/j)log j is at most O(log(2j)), including when b=0. Summing over the blocks, adding (10) and using R/J=1+o(1) proves (7). ∎

## 3. Transfer by an integral determinant

Throughout this section fix t in the list with t≥2, n=n_t. There exist absolute constants C₅,C₆ with the following property. Suppose P is a real polynomial of degree ≤D on the hull of an integer interval I with ≥20n+D+5 samples, and y is a sequence there with

    |y|<exp(−C₅ H_t),       |P^{(t)}|≤(C₆ w_t ℓ_t^{20})^{−t}.             (12)

Write v=y−P. Assume F_t(E)v is integer-valued wherever the shifts fit in I. Then

    F_t(E)v=0                                                            (13)

on the interval trimmed by 5n on the right. The integer-valued condition alone is inadequate for the usual triangle inequality on F_t, as its coefficients may be large.

Indeed, on any interval of ≤5n+1 consecutive samples, v differs from some polynomial of degree <t by at most exp(−C₇ H_t). Here C₇ can be taken arbitrarily large by choosing C₅,C₆ sufficiently large in (12). Use the negative Taylor polynomial at the left endpoint. The error from P is bounded by

    (5n)^t/(t!(C₆ w_t ℓ_t^{20})^t) ≤ (10e C₃/C₆)^t,

and H_t≪t. For every A∈𝒜_t the sequence A(E)v is integer-valued by monic divisibility. It vanishes by the approximation just proved, (5), and the order-t zero of A at 1. Hence G_t(E)v=0 on the interval trimmed by n on the right. We use the elementary fact that the gcd of a family of polynomials of degree ≤M is a sum of polynomial multiples of family members with each product of degree ≤2M. Divide by the gcd, use Bézout over the rationals and reduce all multipliers but one modulo the remaining quotient. The last product is then determined by the sum identity. A constant quotient settles the assertion immediately.

Put a=B_t(E)v. This is an integer sequence wherever defined, and it satisfies G_t(E)a=0 on the interval trimmed by 2n. Moreover Lemma 4 and our approximation of v by a polynomial of degree <t give

    |R(E)a|≤exp((C₄−C₇)H_t)                                              (14)

where the shifts fit, since R B_t has order at least t at 1 and degree ≤2n. We claim a vanishes on the interval of the recurrence. Relabel the left endpoint as zero, and extend the first deg G_t values of a to an infinite rational sequence by the monic recurrence G_t. It agrees with a throughout the trimmed interval by forward propagation. If it is nonzero, let Q be its monic minimal annihilator over the rationals and b=deg Q≥1. Polynomial division gives Q|G_t. The Hankel determinant

    det(a_{i+j})_{0≤i,j<b}

is a nonzero integer. A dependence of its columns could be taken rational, and the corresponding linear combination of shifted sequences would vanish identically by the b-th order recurrence and its first b zero values, contradicting minimality.

For the sequence R(E)a the analogous determinant equals

    det(a_{i+j})_{0≤i,j<b} · ∏_{ζ: Q(ζ)=0} R(ζ),                          (15)

with multiplicities. In fact in the column basis of shifts 0,...,b−1 the shift operator has companion matrix for Q. Applying R of that matrix on the right gives the new Hankel matrix, since one may first evaluate on sequences and then take the first b entries. As Q divides G_t it is a product of full cyclotomic factors. Their orders j satisfy φ(j)≤n/10 and thus j≤n³ by j/φ(j)≤1+log₂ j. The right side of (15) has absolute value ≥exp(−C₄ b H_t) by (7). All the entries on the left use original samples, since b≤n/10, deg R≤n and the interval is long enough. By (14) and Hadamard's inequality the absolute determinant is at most

    b^{b/2} exp((C₄−C₇)b H_t).

This is a contradiction on taking C₇ sufficiently large because log n≪H_t. We have proved the claim. Combining B_t(E)v=0 with G_t(E)v=0 by the same Bézout bound proves (13).

## 4. Divisibility through the changes of order

For prime p put g_p(j)=floor(j/(p−1)), and v_p(0)=+∞. The valuation v_p on nonzero rationals is normalized by v_p(p)=1. Call a real polynomial H of degree ≤D admissible at t if for t≤j≤D,

    Δ^j U_t(E)H(0) ∈ ℚ,       v_p(Δ^j U_t(E)H(0)) ≥ g_p(j)−g_p(t)           (16)

for every prime p. In this expression the operators act before evaluation at zero. There is no condition at t=D+1. By the Newton expansion in binomial polynomials, F_t(E)H is integer-valued on all integers. At t=1, admissibility gives that H is constant modulo one on the integers.

Suppose t>s are consecutive orders, H is admissible at t and W₀ is a polynomial of degree <t such that U_t(E)(H+W₀) is integer-valued on D+1 consecutive integers. Define

    q=V(1) ∏_p p^{g_p(t)−g_p(s)},        V=U_t/U_s.

Then q is a positive integer with log q≪t and H_new=q(H+W₀) is admissible at s. For the size estimate use (6) and

    Σ_{p≤t+1} (g_p(t)−g_p(s)) log p ≤ (t−s)log t + O(t).

Indeed Σ_{p≤x} log p=O(x) by the prime number theorem, and Σ_{p≤x} (log p)/(p−1)≤log x+O(1). For the latter use Σ_{p≤x} floor(x/p)log p≤log(floor x!) and convergence of Σ_p (log p)/(p(p−1)). Apply (4).

To check the correction, write J=U_t(E)(H+W₀). This polynomial of degree ≤D is integer-valued everywhere on the integer line, by the unit-end recurrence Δ^{D+1} or by Newton interpolation. Hence Δ^j J(0) satisfies the bound in (16) for every j≥0. For j<t the right side is nonpositive, and for j≥t the term from W₀ vanishes. In

    V(1)/V(1+x) = Σ_{i≥0} c_i x^i

we have v_p(c_i)≥−g_p(i). Indeed each normalized geometric sum (1+(1+x)+...+(1+x)^{d−1})/d has i-th coefficient binom(d−1,i)/(i+1), with v_p(i+1)≤g_p(i) since p^a≥1+a(p−1). Products and inverses of these series preserve the bound by superadditivity of g_p and constant term one. Every normalized cyclotomic factor with d>1 is a product of integer powers of these normalized sums by Möbius inversion. Apply the series in Δ, which terminates on polynomials. For s≤j≤D,

    Δ^j U_s(E)H_new(0) = (q/V(1)) Σ_{0≤i≤D−j} c_i Δ^{j+i} J(0).

Every summand with the prefactor is rational of valuation at least

    g_p(t)−g_p(s)−g_p(i)+g_p(j+i)−g_p(t) ≥ g_p(j)−g_p(s).

This proves the assertion.

## 5. Analytic control and descent

We first record an interior estimate. If a polynomial T of degree ≤D is bounded by 1 at the integers in an interval, then at any real x with two-sided margin L≥10(D+1) in that interval,

    |T^{(j)}(x)| ≤ C₈ ℓ_D (C₈ D/L)^j        (0≤j≤D).                      (17)

To see this let d=ceil(D/2), i=floor x, h=floor(L/(d+1)). Interpolate at i+ah for |a|≤d. In the scaled variable z=(u−i)/h the basis for a=0 is ∏_{l=1}^d (1−z²/l²), bounded on |z|≤r by exp(O(r)) since Σ_{l≥1} log(1+r²/l²)≤∫₀^∞ log(1+r²/v²)dv=O(r). For a≠0 omit the factor with l=|a| and multiply, up to sign, by

    z(z+a)/a² · d!²/((d−|a|)!(d+|a|)!).

The factorial ratio is at most 1. The sum of the moduli of the basis polynomials on the disk is thus ≤C ℓ_D exp(Cr) for r≥1. For j=0 take r=1. For j≥1 take the Cauchy circle of radius j about (x−i)/h inside the disk of radius j+1, then use j!≤j^j. This proves (17).

At order t use a polynomial P of degree ≤D with

    P ≡ mX+H mod 1 on all integers,

where H is admissible at t, and y(j)=rep(m X(j)) satisfies (12) together with P on the current interval. Then F_t(E)(y−P) is integral by (16). Section 3 gives Δ^t U_t(E)(y−P)=0 on a trimmed interval. Thus U_t(E)(y−P) is a polynomial sequence of degree <t there, and equals U_t(E)W₀ for a real polynomial W₀ of degree <t. This uses invertibility of U_t(E) on polynomials of degree <t, since U_t(1)≠0. It follows that

    U_t(E)(H+W₀)=U_t(E)(H+y−P)

is integer-valued there. We leave D+1 or more such samples. Section 4 therefore lets us update

    P_new=q(P+W₀),     H_new=q(H+W₀),      m_new=qm,                      (18)

preserving the congruence and giving admissibility at s.

To bound the new derivative use the polynomial

    C_t(z)=B_t(z)/(z−1)^t.

It is a product of exactly t geometric sums with lengths ≤w_t and nonnegative coefficients. It is divisible by U_t. On an interval trimmed by at most 7n_t on the right,

    T=C_t(E)(P+W₀)/C_t(1)

equals C_t(E)y/C_t(1) at the integer samples, and is thus bounded there by 1. The analytic function C_t(1)/C_t(exp z) has j-th Taylor coefficient of modulus ≤2^t (4w_t)^j. On |z|≤1/(4w_t) every normalized factor of the denominator differs from one by at most exp(1/4)−1<1/2, so use the Cauchy bound. As E acts on polynomials by exp(d/dx), we may invert exactly by this reciprocal series with z=d/dx. By (17), whenever 4w_t C₈ D/L≤1/2 we obtain on the interior with margin L

    |P_new^{(s)}| ≤ q 2^{t+1} C₈ ℓ_D (C₈ D/L)^s.                          (19)

Indeed, the terms with derivative order s+j≤D sum geometrically and the rest vanish.

Start at t=D+1 with P=X, H=0, m=1. At each replacement impose the constraint

    ‖mx‖ < exp(−C₅ H_t)

on the original circle variable x and update m as in (18). At t=1 impose also ‖mx‖<1/8. These finitely many constraints define S independently of X, because each q depends only on the fixed polynomials in §1. To see the measure bound, divide the circle of each multiple into equal half-open intervals of length at most its threshold, using the ceiling of the reciprocal threshold as the number of intervals. In the original circle some joint cell of this partition has measure at least the product of the reciprocal counts. Subtracting any point of that cell gives a subset of S. By (4) the sum of all H_t is

    ≪ (1+D/W)ℓ_D^7.

Indeed there are O(ℓ_D²) steps and t/w_t≤1+(D+1)/W. This proves (2).

Now take X as in Proposition 2. At the initial order P^{(t)} vanishes identically. Let J₀ be the total number of replacements and L=k/(100(J₀+1)). At each step trim 2L at either end of the real interval, starting with [0,k−1], using the integer samples before each trim. The length condition in Proposition 2 ensures 7n_t+5≤L, L≥10(D+1), and leaves ≥D+1 samples after all the required trims, with the central third retained. It also ensures 4w_t C₈D/L≤1/2. In (19) the s-th root is at most C ℓ_D D/L since s≥t/2 and log q≪t. Taking the constant in Proposition 2 sufficiently large, this is at most

    (C₆ w_s ℓ_s^{20})^{−1}.

This proves (12) at each next order. Increase C₆ if necessary so that at order 1 the derivative bound is ≤1/100. The final H is constant modulo one on the integers. Since |rep(mX(j))|<1/8, adjacent differences of P(j)−rep(mX(j)) in the surviving interval are integers of modulus <1. Subtract this constant discrepancy from P. It is congruent to H modulo one, so (3) holds. This proves Proposition 2.

## 6. Globalizing and transferring to integers

Let r_{k,D}(M) be the largest size of a subset of [M] containing no k successive integer values of a nonconstant real polynomial of degree ≤D. Then r_{k,1}(M)=r_k(M). We will only make the step from D to 2D with k>2D.

**Lemma 5.** For these D,k there is a positive cost κ_D with

    κ_D ≪ (1+D²/k) ℓ_D^{50},      κ_D≤D,                                  (20)

such that for h distinct sufficiently large primes p with product ≥M and maximum p_*,

    M'=1+h p_*²,
    r_{k,D}(M)/M ≥ (1+C_k h)^{−1} ∏_p (2^{−κ_D}−C_k/p)
                       · r_{k,2D}(M')/(2M').                             (21)

Constants in (20) are absolute, and C_k in (21) may depend on the fixed k.

*Proof.* First use S and m of Proposition 2 if available, with the absolute length constant large enough for the central third to contain at least 2D+1 integer samples. Set κ_D=log₂(1/|S|). For each p>m take all residues a mod p such that a/p∈S. The count is |S|p+O_k(1), by the finite number of intervals, and

    y_p(a)=rep(ma/p),       Z_p(a)=p y_p(a)∈ℤ

are injective in a. We have |y_p|<1/8. In the product of these residue sets, keep only a most populous bin of tuples according to Σ_p y_p(a_p)², as follows.

For 0≤j<k choose real weights b_j equal to 1 outside the central third and annihilating all polynomials of degree ≤2D. Use a Vandermonde matrix on 2D+1 central samples and set the remaining central weights to zero. Put b_*=Σ_j |b_j|. Divide [0,h] into at most 1+4b_*h intervals of length ≤1/(4b_*). This gives the bins. Suppose a sequence of k remaining tuples is generated modulo one in each coordinate a_{p,j}/p by a polynomial of degree ≤D. By (3) take a polynomial lift P_p in that coordinate. We have

    Σ_j b_j Σ_p y_p(a_{p,j})²
       = Σ_p Σ_{j outside the central third} (y_p(a_{p,j})²−P_p(j)²).

The left side has modulus ≤1/4 by binning, since Σ_j b_j=0. Each summand on the right is either zero or ≤−3/4, since the two arguments being squared differ by an integer and |y_p|<1/8. Consequently y_p agrees with P_p on the whole sequence. Binning thus resolves all endpoints simultaneously.

Within this bin keep the tuples whose sum Σ_p Z_p(a_p)² belongs to one integer translate of an extremal set for r_{k,2D}(M'). Averaging over shifts from −M' to M'−1 retains at least the fraction r_{k,2D}(M')/(2M') since every sum lies between 0 and M'−1. Finally translate the residue vector of each u∈[M] by a single common tuple of independent shifts uniform modulo the corresponding primes. Retain u if its shifted vector belongs to the selected class. Averaging gives the density in (21) for some shifts.

Indeed a forbidden sequence u_j in the retained integers would give a polynomial modulo one in each coordinate by dividing u_j by p and adding a constant. Hence all Z_p(a_{p,j}) would be real polynomial sequences of degree ≤D. As k>D there are two distinct values u_j, and a nonzero difference of size <M cannot be divisible by all the primes. Some lifted coordinate therefore varies. The squared sum is a nonconstant polynomial of degree ≤2D by positivity of the sum of squares of the leading coefficients at the highest varying degree. This contradicts the selection by a translate and proves the required exclusion.

For a baseline at any D take S to be an open arc centered at zero of length 2^{−D}, use m=1 and omit binning. The (D+1)-st differences of the centered lift of each polynomial sequence are integers of absolute value <1, so they vanish. This gives (21) with κ_D=D.

Choose the cheaper option. To verify (20) for large D, whenever k≥2 C D ℓ_D^{46} in Proposition 2 take

    W=min(D,floor(k/(C D ℓ_D^{40}))).

This meets the hypotheses, and (2) costs O((1+D²/k)ℓ_D^{47}) bits. For smaller k the baseline satisfies (20) since D²/k>D/(2 C ℓ_D^{46}). A change of the absolute implied constant covers bounded D. ∎

## 7. Small degrees and the quadratic bin

For the rest of the construction k is large. There will be a sufficiently large absolute B and we require \(1\le D\le\sqrt{k}/\ell^B\), where \(\ell=\log(3k)\).

**Proposition 6.** In this range one can take \(\kappa_D\ll D^2\ell^{B+6}/k\) in the following version of the integer transfer. For h distinct sufficiently large primes with product at least M and maximum \(p_*\), put \(M'=1+hp_*^2\). Then
\[
 \frac{r_{k,D}(M)}M\ \ge\
  2^{-h(\kappa_D+o(1))}\frac{r_{k,2D}(M')}{2M'} .
 \tag{7.1}
\]
Here \(o(1)\) tends to zero as h and the least prime tend to infinity, for fixed k. Lemma 5 also implies (7.1) at its stated cost.

We first describe the final step of the lift. It explains why we can stop the approximation argument with a very large denominator. We will apply it simultaneously on h copies of the circle.

**Lemma 7.** Fix k, D, Q with \(2D<k\) and \(Q\) a positive integer. Let \(X=(X_1,\ldots,X_h)\) be real polynomials of degrees at most D. On the k samples \(i=0,\ldots,k-1\) suppose that for each coordinate, modulo one,
\[
 X_u(i)\equiv c_u+R_u(i)+Z_u(i),\qquad
 QR_u\in\mathbb Z[T],\quad \deg Z_u\le D,\quad
 Z_u(0)=0,\quad |Z_u(i)|<1/(4k).
\]
Here \(Z_u\) is a real polynomial. Assume there is one subset I of at least \(2D+1\) indices where the values of \(R_u\) agree modulo one for each u. Write \(\operatorname{rep}\) for the representative in \([-1/2,1/2)\). Suppose
\[
 |\operatorname{rep}X_u(i)|,\ |\operatorname{rep}(QX_u(i))|<1/2-1/k
\]
always, and the k values of \(\sum_u(\operatorname{rep}X_u(i))^2\) belong to one interval of width \(h^{-10^{D+1}}\). Then for sufficiently large h depending only on \(k,D,Q\), every sequence \(\operatorname{rep}(QX_u(i))\) is polynomial of degree at most D on the full k samples.

*Proof.* On I we have \(\operatorname{rep}X_u(i)=a_u+Z_u(i)\) with fixed real \(a_u\), since the lift after subtracting \(Z_u(i)\) lies in \((-1/2,1/2)\) and represents a constant. Write
\[
 a+Z(T)=\sum_{j=0}^D v_j T^j,\qquad v_j\in\mathbb R^h .
\]
Every \(\|v_j\|_2=O_k(\sqrt h)\) by interpolation. The polynomial \(\|a+Z(T)\|_2^2\) has every positive-degree coefficient \(O_k(h^{-10^{D+1}})\), by subtracting the value at one index in I and interpolating on \(2D+1\) members. Descending from \(j=D\) to 1 the coefficient of \(T^{2j}\) is \(\|v_j\|_2^2\) plus \(O_k(\sqrt h\max_{l>j}\|v_l\|_2)\), with empty maximum zero. Hence \(\|v_j\|_2=O_k(h^{-10^j})\) at each step. Thus \(\max_{u,i}|QZ_u(i)|<1/(2k)\) for all sufficiently large h. Subtracting these small values from \(\operatorname{rep}(QX_u(i))\) gives a fixed representative of \(Qc_u\) in each coordinate on every index, as desired. ∎

Only \(O_k(\log(2h))\) bits are lost in selecting one such bin since the sum ranges in \([0,h]\). There is no uniform lower bound required on \(1/Q\) as k grows.



Our task is therefore to force a common collection of at least 2D+1 matching sample positions after approximation by rational polynomials. We first work with individual coordinates. The same partition of the sample positions will be used in all coordinates.

## 8. Rational approximation when pair evaluations have full rank

All implied constants are absolute, except for explicitly fixed multiples in degree or height bounds. For an integral or real polynomial P, write H(P) for maximum absolute coefficient, and M(P) for multiplicative Mahler measure. In one variable M(P)=|lc(P)| times the product of max(1,|α|) over its complex roots, with multiplicity. In several variables use the exponential of the mean log modulus on the unit torus. We use

    M(PQ)=M(P)M(Q),      H(P)≤2^{sum of partial degrees} M(P),      M(P)≤‖P‖₂,

where the last norm is the coefficient Euclidean norm. These follow from Jensen's formula, the elementary symmetric coefficient bound in one variable iterated in each variable, and the arithmetic-geometric mean inequality. In particular M(P)≥1 for nonzero integral P, by the leading coefficient bound along successive variables.

### 8.1 Statement

**Lemma 8.** Let k→∞, 1≤D=o(√k), and A/D→∞. Fix a partition π of 0,...,k−1 into r classes and let

    E={(i,j): i and j are in the same class}.

Assume no nonzero bivariate polynomial of total degree ≤4D vanishes on E. For a real polynomial Y of degree ≤D with constant term zero and all coefficients bounded by one, suppose

    |Y(i)−Y(j)−n_{ij}|≤k^{−A}       ((i,j)∈E)                               (8.1)

for integers n_{ij}. Then the samples Y(i) are within k^{−A+O(D)} of a rational function R(i), regular at all samples and normalized by R(0)=0. We have n_{ij}=R(i)−R(j) on E. All such R on this partition have a single common integral denominator S(X), with degree O(D) and log H(S)=O(D log k), and numerators of the same bounds. Most importantly the number of possible R modulo addition of a polynomial in ℚ[X] is at most

    exp(O(D²(r/k) log k log(2D))).                                           (8.2)

The corresponding polynomials in differences of functions R are of degree ≤D and their coefficient denominators divide one integer of logarithm O(D log k).

The proof first derives a bounded rational approximation by integer determinants. Then a p-adic argument bounds how many independently varying pole residues are possible. At a repeated pole we only count one layer at a time.

### 8.2 Rational approximation

For this section allow (8.1) to have error ≤k^{−A+10} and Y coefficients bounded by k^{10}. This covers all bounded sums used later. Set F(X,Z)=Y(X)−Y(Z). Take the integer matrix on E with all monomials of total degree ≤2D as columns, and append the columns n_{ij} i^a j^b for a+b≤D. If the rank gain were at least half the number of appended columns, choose a maximal independent collection containing all original columns, and a nonsingular square minor on those columns. Subtracting F times the appropriate monomial from every selected appended column gives determinant at most

    k^{O(D³)} k^{−Ω(A D²)} < 1

in absolute value, a contradiction. The original columns were independent by hypothesis. The resulting rank deficiency is a fixed positive fraction of the total number of columns. On a maximal independent set of rows all entries have modulus k^{O(D)}. The pigeonhole principle on integer column weights from 0 through k^{CD} for C large gives a nontrivial integral dependency, since the number of possible row sums is bounded by (k^{CD+O(D)})^{rank}. Hence

    P(i,j)=n_{ij}Q(i,j) on E,      deg P≤2D,    deg Q≤D,     Q≠0,

with log heights O(D log k).

We claim every real polynomial B of degree ≤2D obeys

    H(B)≤k^{O(D)} max_E |B|.                                                (8.3)

Normalize H(B)=1. The multiplication map C↦BC from polynomials of degree ≤D into polynomials of degree ≤3D has smallest singular value ≥2^{−O(D)} by the Mahler inequalities above. Its range has dimension ≫D². Take a nonsingular monomial evaluation minor of total degree ≤3D on E. On unit vectors in that range the evaluation norm on the chosen rows is ≤k^{O(D)} max_E |B|, while on all unit vectors it is ≤k^{O(D)}. Taking an orthonormal basis adapted to the range and applying Hadamard to the determinant, which has absolute value ≥1, proves (8.3). In particular H(P−FQ)≤k^{−A+O(D)}.

Because F(X,Z)+F(Z,W)=F(X,W), the numerator after clearing denominators in

    P(X,Z)/Q(X,Z)+P(Z,W)/Q(Z,W)−P(X,W)/Q(X,W)

has integral coefficients of modulus ≤k^{−A+O(D)}. It vanishes identically. Specialize W to an integer z from 0 through D such that Q(X,z) is not identically zero. We obtain P(X,Z)/Q(X,Z)=R₀(X)−R₀(Z) with R₀=P(X,z)/Q(X,z). After canceling the integral gcd, write R₀=U/S, with coprime integral polynomials of log heights O(D log k), degrees ≤2D, and

    H(U−(Y−Y(z))S)≤k^{−A+O(D)}.                                            (8.4)

Indeed specialization loses at most k^{O(D)}, and division by a nonzero integral factor of a polynomial of degree O(D) loses at most 2^{O(D)} times a polynomial in D by the Mahler inequalities. The same bounds hold when R₀ is identically zero.

For any primitive irreducible factor T of S of degree e≥1, evaluating (8.4) at roots of T gives

    1≤|Res(T,U)|≤M(T)^{2D} k^{e(−A+O(D))}.

Here deg((Y−Y(z))S)≤2D because the original degree of Q was ≤D. Consequently

    log M(T) ≥ (A/(3D)) e log k                                             (8.5)

for k sufficiently large. No such T has an integer root on the sample interval. The denominator S(i) is then a nonzero integer bounded in modulus by k^{O(D)}. Subtract R₀(0) to normalize R(0)=0. The coefficient, sample and denominator bounds remain of the same order. In particular R(i)−R(j) is a rational of denominator at most k^{O(D)} within k^{−A+O(D)} of n_{ij}. It must equal n_{ij}, including where the original bivariate denominator vanished. Every nonconstant irreducible factor of the reduced denominator of R still satisfies (8.5).

Uniqueness holds among approximants of these bounded degrees and heights. At every sample a difference smaller than k^{−A+O(D)} vanishes exactly by the denominator bound. Clearing denominators gives equality identically, since k exceeds all the resulting degrees. Thus the rational assignment commutes with all integer linear combinations of at most k³ inputs, with coefficients ≤k³ in modulus, by applying the same argument to one partial sum at a time. Specifically, the input and error bounds at the start of this section hold at every partial sum, and the difference compares just three rational functions of bounded heights each time.

### 8.3 One denominator

The set of possible rational approximants is finite. Take the polynomial lcm of their primitive denominators. To see its degree is O(D), if necessary select a sublist of length O(D) witnessing the first time its degree exceeds the individual degree bound. For each factor choose a root with the highest pole order witnessed. In a linear combination, losing that order is one proper linear condition on the coefficients. A uniform integer choice in 0,...,k² avoids all these conditions simultaneously with positive probability, by a union bound over O(D) factors. The combination must be the single bounded approximant to the combined input by §8.2. This contradicts its individual degree bound. The same combination argument on a witnessing sublist for the whole lcm gives log Mahler measure O(D log k) and hence the required coefficient bound on the primitive lcm.

A rational function U/S in lowest integral terms may also have a scalar denominator, the content of S. For each prime p the minimum coefficient valuation of a polynomial is additive under multiplication by Gauss's lemma, and extends to rational functions by subtraction of the denominator valuation. The negative part of this valuation on U/S, taken as a nonnegative integer, is exactly the exponent of p in the scalar denominator. In a uniform random sum with independent coefficients 0 or 1, a given prime's maximum such exponent among the summands, if positive, is retained with probability at least half. Indeed, toggling one witness for that exponent changes the sum by a function with precisely that valuation. Therefore the expected log scalar denominator is at least half the log of the scalar lcm. If this lcm exceeded the claimed bound, select a sublist up to the first time its logarithm exceeds twice the individual uniform upper bound. This takes O(D log k) summands, since every strict enlargement increases the log by at least log2. The expectation would contradict §8.2.

Combining these two lcms gives one denominator S. All integral numerators have log height O(D log k) by multiplicativity of Mahler measure, and degrees O(D). A difference which is polynomial has coefficient denominators dividing the scalar lcm by Gauss's lemma. Multiplying such a difference by the scalar lcm, the same integer polynomial approximation argument at the samples using consecutively spaced forward differences of order D+1 forces the polynomial degree to be ≤D. Indeed all these integer differences are O(2^D k^{−A+O(D)}) and hence zero, and there are more than enough samples for a degree O(D) polynomial.

### 8.4 A bound for the residues of numerator vectors

We now work at an arbitrary intermediate step. Write S for the primitive part of the current denominator, separating out any scalar. Its nonconstant factors satisfy (8.5), its degree is O(D), and log M(S)=O(D log k). Let 𝒰 be any finite set of integral numerators of degree O(D) and log height O(D log k), such that for each U∈𝒰,

    U(i)/S(i)−U(j)/S(j) ∈ ℤ             ((i,j)∈E).                           (8.6)

Removing an integral scalar from the denominator preserves the assertion by multiplication. Cancel common factors of all numerators and S. If S is constant there is no residue count to make.

Let m be the largest multiplicity of a root in S. At each distinct algebraic root α of S form the nonzero projective vector

    v_α=[U(α): U∈𝒰].

Root classes are defined by equality of these vectors. Group roots further into families by Galois conjugacy of the vectors. A family is a union of entire irreducible factors. Write S_F for the product of the factors in a given family F, with their full multiplicities. Fix one primitive irreducible T in F having multiplicity m. Write e=deg T and w for the number of roots of T having any given projective vector in this family. Every vector in the family occurs among the roots of T by Galois transitivity, and the number of distinct vectors is d=e/w.

Put σ=k/(2r), and call samples good if their π class has size at least σ. There are at least k/2 good samples. We claim

    m log M(T) ≪ (w/σ) log M(S_F).                                         (8.7)

This will pay for one residue choice in each family meeting the maximum multiplicity.

First, there exist integer linear combinations U,V of vectors in 𝒰, with the same degree and log-height bounds, such that U does not vanish at any root and

    B(X,Z)=U(X)V(Z)−V(X)U(Z)

is nonzero at every pair of roots in different projective classes. To construct them, take a rational vector space basis selected from 𝒰 (size O(D)). Avoid finitely many proper linear conditions for U, then for V, by integer choices of coefficients between 0 and k³. The union bound works since there are O(D²) conditions. Both combinations satisfy (8.6). On every pair in E,

    S(i) divides U(i)S(j),         S(i) divides B(i,j).                       (8.8)

Indeed write U(i)/S(i)=U(j)/S(j)+n_U and likewise for V. Subtracting after multiplication by V(j) and U(j) produces the second assertion.

We record the valuation bound used below. For each prime p fix compatible images of the algebraic roots in an algebraic closure of ℚ_p, and write ν=ν_p with ν(p)=1. A root is called integral at p if ν≥0. We have

    ∑_p (log p) ∑_{α,β integral at p, B(α,β)≠0} ν B(α,β)
         ≪ D² log M(T)+ e D² log k,                                         (8.9)

where α ranges over roots of T and β over roots of S including multiplicities. Also

    ∑_p (log p) ∑_{α integral at p} ν U(α)
         ≪ D log M(T)+ e D log k.                                          (8.10)

For (8.9) let n=deg S and l=O(D) bound both partial degrees of B. The product of all nonzero B(α,β), including the nonintegral roots, is a nonzero rational by Galois invariance. Multiplying it by lc(T)^{ln} lc(S)^{le} gives an integer whose valuation dominates the indicated sum at each p. In fact a possibly negative valuation is bounded below by −l((−ν α)_++(−ν β)_+), where t_+=max(t,0), and the sum of the negative parts of root valuations is the valuation of the leading coefficient for a primitive integral polynomial. The latter identity is the multiplicative Gauss norm formula applied to the linear factors. At the complex place this integer has log modulus at most

    O(e n D log k) + l n log M(T) + l e log M(S),

giving (8.9). The same argument for the resultant with U proves (8.10).

For each p assign every integral root α of T to a good index i maximizing λ_α=ν(i−α). For every other good index j, ν(j−α)≤ν(j−i). By the Gauss norm formula, ν T(j) is the sum of ν(j−α) over integral roots. Summing over primes, the contribution lost by using only the assigned indices is at most

    O(e k log k),

since the sum of log|j−i| over all j≠i is ≤k log k, or equivalently since the sum of valuations is bounded by the valuation of (k!)². Here i may depend on p, so use the uniform factorial bound before summing. The sum over good j of log|T(j)| is at least

    (k/2−e)(log M(T)−O(e log k)).

For this last assertion, omit at most one closest integer per complex root. At every remaining index each distance to a root is at least max(1,|α|)/(4k), and every omitted nonzero integral value has nonnegative log modulus. From (8.5),

    ∑_p (log p) ∑_{α integral at p} λ_α  ≫ k log M(T).                         (8.11)

Fix p and a good class C. Among the roots assigned to C, if any, choose α₀ maximizing λ. If another assigned root α has different projective vector, then

    λ_α ≤ ν B(α₀,α).

Indeed B vanishes to at least this valuation at the assigned pair by (8.8), and replacing the two integral arguments by their roots changes B by terms of valuation ≥λ_α. By (8.9) the total discarded λ over all classes and primes, weighted by log p, is O(D² log M(T)+e D² log k), since each assigned root occurs only once at a given p.

There remain at most w roots assigned to C. For any such root α assigned to i and for every j∈C, (8.8) and T^m dividing S give

    mλ_α ≤ ν U(i) + ν S_F(j) + ν (S/S_F)(j).

The contribution of U(i), truncated at mλ_α, is ≤mν U(α) by the ultrametric inequality. Write the last term as a sum of ν(j−β) over integral roots outside F with multiplicity. Each such summand, truncated at mλ_α, is ≤m ν B(α,β). This follows since B(α,β)≠0 and its valuation is at least min(λ_α,ν(j−β)) by (8.8). These truncations preserve the upper bound on mλ_α because all terms are nonnegative. We get

    mλ_α ≤ ν S_F(j) + mν U(α)
              + m ∑_{β integral outside F} ν B(α,β).

Average over j∈C and sum over the at most w remaining roots there. Summing over classes and primes and including the previously discarded roots gives

    m ∑_p (log p) ∑_α λ_α
       ≤ (w/σ) ∑_{good j} log|S_F(j)|
          + O(m D² (log M(T)+e log k)).

The first sum on the right is at most O(k log M(S_F)) before multiplication by w/σ, by (8.5). The error is o(m k log M(T)) since D²=o(k) and log M(T)≫e log k. This proves (8.7) by (8.11).

### 8.5 Packing and iteration

In a given family F, the residue values of U∈𝒰 at all its roots are determined by its values at the roots of T. In fact any root has the same projective vector as some root of T, so their U-values are proportional, with the same factor for every allowed U. The ambient real vector space for the value vector on T has dimension at most d=e/w. There is one complex parameter per projective class, with conjugate parameters for classes interchanged by complex conjugation. A class fixed by conjugation has at most one real degree of freedom because the value is then proportional to its complex conjugate.

Let l=O(D) bound the numerator degrees. Normalize the coordinates at roots α by dividing by k^{CD}max(1,|α|)^l with C large, placing all value vectors in the maximum norm unit ball. Distinct vectors have distance at least

    k^{−CD} M(T)^{−l/e}

in this norm. Indeed their difference comes from a polynomial not divisible by T and the nonzero integer resultant bounds the product of the unnormalized coordinate differences from below by |lc(T)|^{−l}. Volume packing in real dimension ≤d bounds the log number of residue choices on F by

    O(dD(log k + log M(T)/e))
       ≪ (D/w) log M(T)
       ≪ D log M(S_F)/(mσ),

by (8.5) and (8.7). For each family with any root of maximal multiplicity choose one such T. The summed log cost of fixing the numerator residue modulo all distinct maximal-multiplicity factors is at most

    O(D log M(S)/(mσ)).

Within each resulting fibre, subtract a representative numerator and divide by the product of the distinct maximal factors just fixed. Divide the denominator by the same product. This leaves (8.6) valid since it represents differences of the original rational functions. Cancel any further common factors as necessary. The maximum pole multiplicity drops by at least one. Throughout this procedure the new numerator can be written as one original numerator minus one other original numerator divided, after subtraction, by the entire product of factors removed so far. The Mahler inequalities therefore give uniform log heights O(D log k) without compounding the loss over different levels. The denominator's Mahler measure cannot increase, and (8.5) continues to hold for every remaining irreducible factor.

After at most O(D) levels the residual denominator is constant. Functions within a terminal fibre differ by a polynomial. Summing the maximal log branching costs over the decreasing positive integers m gives

    O(D² log k log(2D)/σ),

as asserted. Together with the final observation of §8.3 this proves the lemma. ∎

**Corollary 9.** If r<k/(8D), all the rational functions R of Lemma 8 are polynomials of degree ≤D.

*Proof.* Suppose a reduced denominator has a nonconstant factor. Apply (8.7) with a single numerator after removing the scalar denominator by multiplication, choosing a factor T of maximal multiplicity. There is then just one projective class and one family, with w=deg T. The lower bound (8.5) and the denominator log height bound O(D log k) imply σ≪D²/A=o(D). This contradicts σ=k/(2r)>4D. The degree bound follows by comparison with the zero approximant in §8.3. ∎

## 9. The case of pair evaluations of deficient rank

**Lemma 10.** Suppose 1≤D≤√k/ℓ^B, r≤k/ℓ^B with B a sufficiently large absolute constant, A/(Dℓ)→∞, and a nonzero bivariate polynomial of total degree ≤4D vanishes on the set E of within-class pairs. Then under (8.1) there is a polynomial R of degree ≤D over ℚ with R(0)=0, log common coefficient denominator O(Dℓ²), and

    H(Y−R)≤k^{−A+O(D)},          R(i)−R(j)=n_{ij}  on E.                       (9.1)

For fixed π all such R have one common coefficient denominator with the same logarithmic bound.

### 9.1 Rich lines

We use Gal Binyamini, Raf Cluckers and Dmitry Novikov, [arXiv:2302.04209v2, Theorem 2, (27), p. 7](https://arxiv.org/pdf/2302.04209v2), published [IMRN 2024, 9256–9265](https://doi.org/10.1093/imrn/rnae034). The version checked is dated 20 September 2023. In ambient affine dimension two, an integral curve of degree e over a subfield of ℂ has O(e² k^{1/e}(log k)^C) integer points with both coordinates of absolute value ≤k, for k>2 and absolute constants. Factor the vanishing polynomial over ℂ into irreducibles. Components of degree between 2 and log k contribute in total O(D √k (log k)^{C+1}) points. Components of degree above log k give O(D²(log k)^C) points. Together these are o(k) uniformly when B>C+2, as we assume.

Discard the vertices incident with these exceptional pairs. Also discard all vertices on the first coordinate of a vertical line component and on the second coordinate of a horizontal line component. This costs O(D) vertices and removes such pairs. Finally discard the vertices incident with pairs on any remaining line with ≤4D points of E, at a further cost O(D²). We retain k−o(k) vertices. Any two distinct retained vertices of the same π class are paired by a rich line

    Z=g(X)=aX+b,        a≠0,

meaning the line has >4D points of the original E. Every such line must be a component, since a polynomial of degree ≤4D vanishing at that many points on the line vanishes on the entire line. The family 𝒢 of these maps is closed under inverses by symmetry of E. It has size ≤4D. Its coefficients are rational of numerator and denominator bounded by k^{O(1)} by using two integer points. We include the diagonal if present.

### 9.2 Rational approximations on lines

Allow, as in §8, inputs with coefficients bounded by k^{10} and errors ≤k^{−A+10}. For a fixed rich line g let Y_g=Y−Y∘g. At each of the >4D source indices i on this line, Y_g(i) is within k^{−A+10} of the integer n_{i,g(i)}. There exists a rational function R_g=U_g/S_g with numerator degree ≤2D and denominator degree ≤D, in lowest integral terms, satisfying

    log H(U_g), log H(S_g) ≪ D log k,          H(U_g−Y_g S_g)≤k^{−A+O(D)}.     (9.2)

As usual the zero polynomial satisfies every upper height bound. To prove this append n_{i,g(i)} i^j (0≤j≤D) to the monomial evaluation matrix 1,i,...,i^{2D} on these indices. A rank gain of at least half the new columns gives a nonzero integer minor bounded by k^{O(D²)} k^{−Ω(AD)}, by subtracting the corresponding Y_g multiples. Otherwise the pigeonhole argument in §8.2 gives P(i)=n_{i,g(i)}Q(i), degrees ≤2D,D, with Q nonzero, heights k^{O(D)}. Interpolation on 2D+1 distinct integer samples gives H(P−Y_g Q)≤k^{−A+O(D)}. Canceling common factors preserves this bound by the Mahler inequalities.

Every nonconstant primitive irreducible factor T of S_g, of degree e, satisfies

    log M(T) ≥ (A/(3D)) e log k                                               (9.3)

by the nonzero resultant with U_g as in (8.5). In particular S_g does not vanish at integer samples. Rational separation and (9.2) give R_g(i)=n_{i,g(i)} on the entire rich line.

For a word in 𝒢 of any bounded length, define R for the composite by successively using

    R_{h∘g}=R_g+L_g R_h,                  L_g F=F∘g.

The resulting rational function has degrees O(D), log heights O(D log k), and after clearing denominators it approximates Y minus Y composed with the word to coefficient accuracy k^{−A+O(D)}. This follows by telescoping, using the polynomial heights of every affine substitution. The constants can depend on the fixed word length. Two representations of the same affine map by bounded words therefore give identical rational functions, by cross multiplication and integrality. We only need words of absolute bounded length here, for example length ≤100 in all identities below. Longer formal recursions in §9.4 use algebraic identities already proved at bounded length.

Write P_g for the polar part of R_g, the sum of its principal parts at finite complex poles, without its polynomial part. Precomposition by an invertible affine map preserves this splitting. Consequently all the displayed cocycle identities hold for P in place of R. The polar parts are finite sums of powers (X−α)^{−j} with j≥1.

### 9.3 Why common poles are impossible

Suppose for some pole α there are ≫k distinct sources i, each lying on a rich line g for which α is a pole of R_g. Let T be its primitive minimal polynomial of degree e. For each of these i choose one such g. Since R_g(i) is integral, T(i) divides U_g(i). As in (8.11), for each prime p assign each p-adically integral root γ of T to the chosen source i maximizing ν_p(i−γ). Calling this maximum λ_γ, we have

    ∑_p log p ∑_γ λ_γ ≫ k log M(T).

Indeed the sum of log|T(i)| over the chosen sources is ≫k log M(T) by (9.3) after excluding at most e root-nearest points. The loss from all but the nearest p-adic sample per integral root sums to O(e k log k) by the factorial bound.

At the assigned index, ν_p U_g(i)≥ν_p T(i)≥λ_γ. Thus ν_p U_g(γ)≥λ_γ. Summing the univariate resultant bound (8.10) over the at most 4D possible g with this pole gives

    k log M(T) ≪ D²(log M(T)+e log k).

This contradicts (9.3) and D²=o(k).

We shall repeatedly use the following coverage observation. Orient each pair of distinct retained vertices in each π class by selecting a rich line and its inverse, choosing whichever direction has slope of modulus >1 when possible. On translations choose positive displacement. Either direction of a reflection is allowed. We may exempt a single fixed reflection. Its edges form a matching. A class then has at most two vertices with no outgoing nonexempt edge, since any pair of such vertices must be exempt. Hence at least k−o(k)−2r vertices are sources. In particular it suffices to show that, whenever some polar part is nonzero, there is a fixed list of O(1) poles such that every oriented nonexempt map has at least one pole on this list.

### 9.4 Polar parts of the affine cocycle

Write T_h for substitution X↦X+h, writing also P_h for the polar part associated to that translation when it has a bounded word. For h≠0 the operator 1−T_h is injective on finite polar parts, since a nonempty finite pole set cannot be translation invariant.

#### Case A. No nonzero translation is generated

Any commutator of affine maps has slope one. Thus all generators commute and all nonidentity generators have the same fixed center z. There must be an expansion among the generators. Otherwise there is at most one nonidentity map, the reflection about z, which contradicts the coverage observation. Fix an expansion g₀. Commutation gives

    (1−L_{g₀})P_g=(1−L_g)P_{g₀}.

The operator 1−L_{g₀} is injective on finite polar parts. A finite invariant support could only consist of z, where every term of order j is multiplied by a₀^{−j}≠1. Thus if any polar part is nonzero, P_{g₀} is nonzero. The center z is rational of height k^{O(1)}. It cannot be its only pole, by (9.3). Take a pole α of P_{g₀} at maximum distance from z. For every expansion g, the right side has a pole at α since pulling back by g strictly contracts distances in the support. The greatest distance on the left equals the greatest distance of a pole of P_g, by the same strict contraction. Thus P_g has a pole at α. The only possible reflection is exempt, so §9.3 gives a contradiction.

#### Case B. A nonzero translation is generated

Choose a positive translation t represented by a word of length at most four. Indeed a translation generator or its inverse suffices, or the commutator of two noncommuting generators or its inverse. If all commute with no nonzero translation generator, the common fixed center rules out any nonzero translation in the group.

For every g of slope a the conjugate translation at also has a bounded word. Commutation of translations and the identity g∘(X+t)=g(X)+at give

    (1−T_t)P_{at}=(1−T_{at})P_t,
    (1−T_t)P_g=P_t−L_g P_{at}.                                             (9.4)

If P_t=0, injectivity gives P_{at}=0 and then P_g=0 for all g.

First suppose there is some |a|≠1. Choose g or its inverse so the slope a has reduced denominator q≥2, and put U=L_{g^{-1}}. In particular U T_h=T_{ah} U. Define a formal sequence of finite polar parts

    Z₀=P_t,      Z_{n+1}=U Z_n−(1−T_{a^{n+1}t}) U P_g.

Then Z₁=P_{at} by (9.4). Writing Δ_n=1−T_{a^n t}, we have Δ₀ Z₁=Δ₁ Z₀. Applying U to this relation inductively proves Δ_n Z_{n+1}=Δ_{n+1} Z_n, because the new correction terms cancel by commutativity. The operators Δ_i commute and are injective. Hence Δ_i Z_j=Δ_j Z_i for all i,j. To propagate along successive indices multiply the desired identity by an intermediate Δ_l and use the two identities through l, then cancel Δ_l.

It follows that Δ_n P_t belongs to the image of 1−T_t for every n. The quotient of the finite polar parts by this image records, for each order of pole and each orbit in ℂ/tℤ, the sum of its coefficients along that orbit. Indeed the kernel of this recording is generated by consecutive differences on each orbit, by finite telescoping. The class of P_t in this quotient is invariant under shifts by a^n t for every n. These shifts have order q^n on ℂ/tℤ. A nonempty finite support cannot be invariant under all of them. Thus P_t=(1−T_t)A₀ for one finite polar part A₀.

Now (9.4) and injectivity imply for every generator g, of any slope a,

    P_{at}=(1−T_{at})A₀,       P_g=A₀−L_g A₀ .

If A₀≠0 a fixed list of at most three poles suffices in §9.3. For expansions, if there is a nonreal pole use a pole of greatest absolute imaginary part, which must be mapped outside the support. If all poles are real and not all equal, at least one of the two extreme poles must map outside by strict expansion of their interval. With only a single real pole, even an expansion fixing it changes the leading principal coefficient. For positive translations a pole of largest real part is mapped outside. For reflections X↦−X+b, a pole of smallest or largest real part maps outside unless b is the sum of the two extreme real parts. Exempt this one reflection. The contradiction of §9.3 follows.

It remains to treat a group consisting of translations and reflections only, with P_t≠0. Let m₀,M₀ be the extreme real parts of poles of P_t. For any positive translation h in the family, commutation gives

    (1−T_t)P_h=(1−T_h)P_t.

The rightmost poles on the right are exactly the rightmost poles of P_t, and on the left exactly the rightmost poles of P_h. They are common. For a reflection g(X)=−X+b, since P_{−t}=−T_{−t}P_t, (9.4) gives

    (1−T_t)P_g=P_t+T_t L_g P_t.

The added term has extreme real parts b−M₀−t and b−m₀−t. If b<m₀+M₀+t then the rightmost poles are again those of P_t. If b>m₀+M₀+t then the leftmost poles are those of P_t, so P_g has the corresponding poles shifted to the right by t. The equality case is a single exempt reflection. Again two fixed poles suffice and §9.3 gives a contradiction.

This proves that all the R_g are polynomials.

### 9.5 Polynomial recovery

Every R_g has degree ≤D since its coefficients above that degree would have to be smaller than a nonzero rational of its denominator by (9.2). Its common coefficient denominator has log O(D log k), and its coefficients approximate Y_g to k^{−A+O(D)}. The same is true of each bounded word, and in the case of a translation of the degree bound D−1.

If a nonzero translation t occurs, use that bounded word. Writing Y(tX) in the binomial basis with zero constant coefficient, its coefficients of positive index l are minus the forward differences of order l−1 at zero of Y_t(tX). Use R_t(tX) instead to recover a rational polynomial R(X) approximating Y(X). The errors and coefficient bounds have changed by at most k^{O(D)}, since t has numerator and denominator k^{O(1)}. If t=u/v in lowest terms, one coefficient denominator for R is the product of the common denominator of R_t with |uv|^D D!. Thus (9.1) follows by rational separation at the pairs of E.

In the remaining case all nonidentity maps share the rational center z=A₀/B₀ written in lowest terms, of height k^{O(1)}. Write Y(X)=∑ y_l(X−z)^l. The coefficient of degree l in this basis in Y_g is (1−a^l)y_l if g has slope a. For a fixed expansion, use its R_g to recover rational coefficients u_l approximating y_l for 1≤l≤D. Both |1−a^l| and its reciprocal are ≤k^{O(D)}, and each u_l has numerator and denominator k^{O(D)}. In this estimate one can use |a|−1≥k^{−O(1)} for the inverse. For every other rich g the degree-l coefficient of R_g is then exactly

    (1−a^l)u_l

by rational separation. Let Q_g be a common coefficient denominator in the centered basis for R_g, so log Q_g=O(D log k).

### 9.6. Choosing independent slopes

There is a retained set I of size k−o(k), with the center removed if present, and distinct nonzero integers n_i=B₀i−A₀ of size ≤k^{O(1)}. Whenever i,j in I are in the same class, n_j/n_i occurs as the slope of a rich line. The preceding identities give

    Q_g(1−a^d)u_d∈ℤ,     1≤d≤D,     1≤Q_g≤exp(O(Dℓ)),

for each such map g of slope a.

Set t=ceil(log₂(8D)). There is a list of t rich slopes a₁,…,a_t for which every entry has a prime of nonzero valuation absent from all preceding entries. Indeed let F be the union of the prime supports of any list of fewer than t entries. Each slope has numerator and denominator bounded by k^{O(1)}, so |F|=O(ℓ²). For n≠0 let n_F be the largest divisor of |n| supported on F. Uniformly over such F,

    (1/|I|) Σ_{i∈I} log (n_i)_F
        ≪ Σ_{p∈F} log p/(p−1) + |F|ℓ/k
        ≤ C log ℓ.

No p dividing B₀ can divide any n_i, and for any other p the number of indices with p^a dividing n_i is at most k/p^a+1. The nonzero terms have a log p=O(ℓ). For the prime sum up through ℓ³ one can use log(m!)≥Σ_{p≤m} floor(m/p) log p with m=floor(ℓ³) and floor(m/p)≥m/(2p). Beyond this cutoff use monotonicity of (log x)/(x−1).

At least |I|/2 indices have (n_i)_F≤ℓ^(2C). If every ratio within a class were supported on F, then the positive integers |n_i|/(n_i)_F would be constant within each class. Thus at most 2ℓ^(2C) such indices would occur in any class, allowing either sign. This gives |I|/2≤2rℓ^(2C)=o(k) upon taking B>2C+1. Therefore a new slope always exists. This proves the list claim by induction. The 2^t subset products are distinct as rational numbers, by using the new prime at the last index at which two subsets differ.

### 9.7. Simultaneous denominator bound

For any prime p occurring in a coefficient denominator let b_p be the maximum denominator exponent and fix d with ν_p(u_d)=−b_p. If at least one of the selected maps has ν_p(Q_g)≥b_p/2, charge that prime to such a map. Over all primes charged this way the sum of b_p log p is at most

    2 Σ_{j=1}^t log Q_{g_j} ≪ tDℓ ≪ Dℓ².

For every remaining p, **all** selected slopes are p-adic units and satisfy a_j^d≡1 modulo p^ceil(b_p/2). This follows immediately from the coefficient identity, including when p initially divides a slope numerator or denominator, since in that case ν_p(1−a_j^d)≤0.

Consequently every subset product is a d-th root of unity modulo the same prime power. There are at most 2d≤2D such units, by cyclicity for odd prime powers and the cyclic subgroup of index at most two for powers of two. Cauchy gives a proportion at least 1/(2D) of ordered subset pairs with coincident residues. Removing the diagonal loses 2^(−t)≤1/(8D).

Write a_j=v_j/w_j in lowest terms, w_j>0. The subset product for J has integer numerator

    N_J=∏_{j∈J} v_j ∏_{j∉J} w_j

over the fixed denominator ∏_j w_j. The N_J are distinct, with log absolute values O(tℓ)=O(ℓ²). Every off-diagonal coincidence for p forces p^ceil(b_p/2) to divide the corresponding nonzero difference of these numerators. Hence the sum of b_p log p over coincident primes is O(ℓ²) for each unequal pair. Double counting and using the lower proportion 3/(8D) gives a total O(Dℓ²) over the remaining primes as well.

After re-centering include the factor |B₀|^D at extra logarithmic cost O(Dℓ). The polynomial

    R(X)=∑_{l=1}^D u_l((X−z)^l−(−z)^l)

has the asserted denominator bound and coefficient approximation. Rational separation proves (9.1) on all pairs, including the discarded ones, since A/(Dℓ)→∞. The argument in §§8.2–8.3 for partial sums and the scalar lcm still applies. Indeed all individual arguments allowed the larger input bounds needed there, the number of strict scalar enlargements required is O(Dℓ²), and the error k^{−A+O(D)} is smaller than the reciprocal of any bounded product of these denominators. Thus a common denominator over all approximants on the partition has log O(Dℓ²). ∎

## 10. A polynomial congruence bound on arbitrary partitions

**Lemma 11.** Fix a partition π into r classes. For each prime p and positive integer a let d_{p,a} be the dimension over 𝔽_p of the space of monomial coefficient reductions modulo p of polynomials f in ℤ_p[X], deg f≤D, f(0)=0, whose values are constant modulo p^a on each class of π. Write

    m=∏_{p≤2CD}p^{b_p},          b_p=ceil(C(D/(p−1)+log_p k)),

with C a sufficiently large absolute constant, and b_p=0 otherwise. Then log m≪Dℓ, using ∑_{p≤u} log p/(p−1)≪log(2u) by the factorial bound.

For each positive integer Q with log Q≪ Dℓ² consider all degree ≤D rational polynomials P vanishing at zero, of coefficient denominator dividing Q, and with integral differences on π. We claim that mP modulo integer coefficients has at most

    exp(O((D+D²r/k)ℓ³))                                                     (10.1)

possibilities.

*Proof.* Subdivide each class into disjoint blocks of size

    σ=min(floor(k/(20D)),max(1,floor(k/(2r)))),

discarding the final remainder. At least k/2 samples remain, partitioned into at least 10D blocks, and D/σ≪1+Dr/k since D²=o(k). Let b(p) be the mean of ν_p(i−j) on ordered pairs of distinct elements drawn within a uniformly chosen block, and put b(p)=0 for σ=1. Then ∑_p b(p) log p≤log k. We show for a>b_p

    d_{p,a} ≪ 1+Dr/k+D b(p)/a.                                               (10.2)

In fact a≥C D/(p−1) for all p, since for p>2CD this even holds with a=1. Choose

    t=min(σ,4D,1+floor(c a/b(p))),

where c>0 is a small absolute constant and the last cutoff is omitted if b(p)=0. Choose uniformly s=ceil(4D/t) distinct blocks and t distinct samples in each, independently across blocks. We have s≤4D, so distinct blocks are available.

For the resulting 4D≤st≤8D samples, the expected sum over all ordered distinct pairs of ν_p(i−j) is

    ≪ D²/(p−1) + D(t−1)b(p).

Indeed the within-block contribution has the asserted bound by definition. Two samples from distinct random blocks are uniform on ordered cross-block pairs, whose total count is ≫k², and the full interval valuation sum is ≤2k ν_p(k!)≤2k²/(p−1). Taking C sufficiently large and c sufficiently small makes the expectation <Da. Therefore some selection has at least D+1 nodes whose individual sums of valuations against all other nodes are <a. Each Lagrange basis denominator on any D+1 such nodes has p-valuation <a.

If d_{p,a}>s, take lifts with independent reductions forming a basis. There is a nonzero ℚ_p-linear combination vanishing at one prescribed representative from each selected block. Normalize the combining coefficients to be integral with one a unit. Its reduction is nonzero by independence. However all the selected nodes have polynomial values divisible by p^a by class constancy. Lagrange interpolation forces every coefficient divisible by p, a contradiction. This proves d_{p,a}≤s and hence (10.2).

Let a_p=ν_p Q. At each prime use the solution module modulo p^{a_p} in the same degree and coefficient convention. Its possible reductions modulo p project onto the space of dimension d_{p,a_p}. For each fixed reduction, subtracting a representative and dividing by p leaves the solution module modulo p^{a_p−1}. More explicitly if H_a is the solution module modulo p^a, this gives |H_a|=p^{d_{p,a}}|H_{a−1}|, with |H₀|=1. For b<a the kernel of multiplication by p^b on H_a is p^{a−b}H_b, since class congruences for the quotient are exactly those modulo p^b. Thus by the Chinese remainder theorem the log number in (10.1) is bounded above by

    ∑_p log p ∑_{b_p<a≤a_p} d_{p,a} .

The first two terms in (10.2) contribute O((1+Dr/k) log Q). The rest contribute O(D log k log(2+log Q)) by the harmonic sum and the bound on ∑ b(p) log p. This proves (10.1). ∎

## 11. Consecutive scales

We now prove Proposition 6. Take m as in Lemma 11. Set
\[
 A=\lceil D\ell^4\rceil,\quad E=\lceil D\ell^2\rceil,\quad
 J=\lceil 2\log_2 k\rceil,\quad Q=(k^E)!.
\]
Here E denotes a grid exponent. Let \(\pi\) be any partition of the k samples into \(r\le k/\ell^B\) classes. Suppose Y is a real polynomial of degree at most D, with zero constant coefficient and remaining coefficients bounded by one. If its differences on pairs within classes are within \(k^{-A/2}\) of integers, Lemma 8 or Lemma 10 applies with parameter \(A/2\). There is a rational function R regular on the samples, \(R(0)=0\), with
\[
 |Y(i)-R(i)|\le k^{-A/2+O(D)},\qquad R(i)-R(j)\in\mathbb Z\quad(i\sim_\pi j).
\]
The error improves to \(k^{-A+O(D)}\) for discrepancies at most \(k^{-A}\). The numerator and denominator have degrees \(O(D)\) and log heights \(O(D\ell^2)\), so each sample denominator is at most \(\exp(O(D\ell^2))\). For fixed \(\pi\) there are at most \(\exp(O(D^2(r/k)\ell^2))\) possibilities for R modulo polynomial differences, by (8.2) or (9.1). Such differences have degree at most D and a common coefficient denominator of logarithm \(O(D\ell^2)\). Lemma 11 thus gives the log count
\[
 \log\#\{(mR(i)\bmod 1)_{0\le i<k}\}\ll (D+D^2r/k)\ell^3 . \tag{11.1}
\]
If \(r<k/(8D)\), R itself is a polynomial of degree at most D by Corollary 9 or Lemma 10. Its coefficient denominator divides Q, since \(D\ell^2=o(E\log k)\), and \(Y-R\) is a small real polynomial on the sample interval.

### 11.1. Selection

For h circle coordinates make the following restrictions on a single coordinate x.

* For all \(1\le j\le J\), the point \(m^j x\) stays at distance \(>k^{-A/3}\) from every boundary of the grid of \(k^E\) equal half-open cells.
* Both \(m^J x\) and \(Qm^J x\) have centered representatives of absolute value \(<1/2-1/k\).

The retained open set is a finite union of intervals of measure \(1-O(1/k)\), by Haar invariance and \(E=o(A)\).

At level 0 use the grid of \(k^A\) equal cells on x itself. At level j from 1 to J use the indicated grid of \(k^E\) cells on \(m^j x\). At each level color all vectors of h cell labels independently and uniformly, making all random choices independent across levels. Use
\[
 \lceil\exp(C h\delta)\rceil \quad\text{colors},\qquad
 \delta=D^2\ell^{B+5}/k.
\]
We describe the monochromatic arrays to exclude. A tuple trajectory means samples of real polynomials of degree at most D in every coordinate, reduced modulo one.

At level 0 exclude all trajectories with \(r_0\ge k/\ell^B\) distinct vectors of labels. There are at most \(\exp(O(D^2\ell^5))\) possible words in a single coordinate. Indeed choose the \(D+1\) real polynomial coefficients modulo integers in \([0,1)\), recording the cells in a subdivision into \(\lceil 10(D+1)k^{A+D}\rceil\) intervals per coefficient. On one box the value at any sample varies by less than \(k^{-A}\), so changes of labels are governed by at most k affine hyperplanes. There are at most \(k^{O(D)}\) regions by the elementary hyperplane arrangement bound. Boundary labels are obtained by increasing the constant coefficient infinitesimally, allowing an infinitesimal enlargement of the box. Thus the log count is \(O(r_0\delta)\).

For \(r_0<k/\ell^B\), in each coordinate write \(x(i)\equiv c+Y(i)\) with Y as above. Let \(\pi_0\) be the partition by joint level-0 labels. On \(\pi_0\) every such Y has discrepancies bounded by \(k^{-A}\), so we can choose R as above with the sharper approximation. Let \(\pi'_j\) be the partition by the joint residues \(m^j R(i)\) modulo one for \(0\le j\le J\), and write \(r'_j=|\pi'_j|\). Then \(r'_0\le r_0\), and \(r'_j\) is nonincreasing. On all levels \(m^jY(i)\) is within \(k^{-3A/4}\) of \(m^jR(i)\), since \(J\log m\ll D\ell^2=o(A\log k)\). Thus the labels at \(j\ge1\) are unchanged if computed from \(m^jc+m^j R(i)\). They distinguish exactly the classes of \(\pi'_j\), since distinct ideal values in any one coordinate have circular distance at least \(\exp(-O(D\ell^2))\), larger than \(k^{-E}\).

We exclude trajectories with \(r'_J\ge k/(8D)\). In this event some \(0\le j<J\) satisfies \(r'_{j+1}\ge r'_j/2\). At this j fix \(\pi'_j\), with \(r=r'_j\). In each coordinate reduce the positive-degree coefficients of \(m^j Y\) modulo integers. Its discrepancies on \(\pi'_j\) are at most \(2k^{-3A/4}<k^{-A/2}\). The rational approximant just established for that polynomial on \(\pi'_j\) must coincide on samples modulo one with \(m^j R\), by the rational separation bound using their sample denominators. Therefore (11.1) bounds the log number of words \(m^{j+1}R(i)\) modulo one by \(O((D+D^2r/k)\ell^3)\). Varying the constant shift for each word gives at most \(k^{E+1}\) label words as the shift crosses grid boundaries. The total log number of possible single-coordinate label words at \(j+1\) is \(O(r\delta)\), using \(r\ge k/(8D)\).

For each excluded event the log count per coordinate just proved is bounded by \(C' \delta\) times the number of distinct joint labels at the indicated level. For large k this number is at least two. With s distinct labels the probability of a monochromatic array is at most \(\exp(-C h\delta(s-1))\). For each fixed choice of levels, partition and sizes, the h-th power of the single-coordinate count times the monochromaticity probability tends to zero as \(h\to\infty\) if \(C> 3C'\). The choices of levels, partitions and sizes are finite at fixed k. Thus for sufficiently large h some colorings exclude all these events simultaneously.

Retain one common combination of colors and one bin as in Lemma 7 for \(\sum_u(\operatorname{rep}(m^J x_u))^2\), maximizing the retained mass. The bit cost is \(O(h\delta\ell)+O_k(\log(2h))\). In every surviving trajectory \(r'_J<k/(8D)\). Reduce the positive-degree coefficients of \(m^JY\) as before and apply the approximation again at \(\pi'_J\). This now gives the **polynomial** case with errors \(<1/(4k)\), common denominator dividing Q and integral differences on every class. Take I to be any largest class, with at least \(2D+1\) samples. Applying Lemma 7 to the polynomials \(m^J x_u\) gives honest polynomial sequences of centered representatives after multiplying by Q.

### 11.2. Transfer at small D

Take the h residue grids \(a_p/p\) from §6 with \(p>Qm^J\), possible for all sufficiently large N at fixed k. Single-coordinate restrictions have cost \(O(1/k)+O_k(1/p)\) bits per coordinate. Use counting measure for the joint selection and the maps
\[
 a_p\longmapsto p\,\operatorname{rep}(Qm^J a_p/p).
\]
These are integral and injective on their residue sets. They take every surviving polynomial trajectory to an honest polynomial trajectory, so the translated sum-of-squares selection and the common residue shifts of §6 give the required transfer. The costs just established imply the cost of Proposition 6 with a further \(o(1)\) cost per coordinate as h and the least prime tend to infinity at fixed k. ∎

## 12. Composition

For D>√k/ℓ^B, (20) implies κ_D≪(D²/k) ℓ^{2B+50}, since 1<(D²/k) ℓ^{2B}. Thus by Proposition 6 and Lemma 5 we have (7.1) with

    0<κ_D≤C (D²/k) ℓ^{2B+50}

throughout 1≤D<k/2. The baseline arc handles the finitely many small k after increasing C.

Put L=log₂ N and D_i=2^{i−1}, 1≤i≤n−1, with n as in Theorem 1. Then 2D_i≤2^{n−1}<k. Set

    T=(2^{n−1} L ∏_{i=1}^{n−1} κ_{D_i})^{1/n},
    h_i=floor(T/κ_{D_i}).

Starting at M_1=N use (7.1) at M=M_i with h_i primes in (M_i^{1/h_i},2M_i^{1/h_i}] and set M_{i+1}=M'. For fixed k and N→∞ an induction gives

    log₂ M_i=(1+o(1)) 2^{i−1} L / ∏_{l<i} h_l ≍_k T^{n−i+1}.

Indeed before each step the prime interval has lower endpoint exponential in at least a constant times T, so the prime number theorem gives enough primes and the sum of their reciprocals is o(1). Then log₂ M'=2(log₂ M_i)/h_i+O(log(2h_i)). At the end log₂ M_n=(1+o(1))T. Keep one point there since k>2^{n−1}. At each preceding step the density loss in bits is ≤h_i κ_{D_i}+o(h_i)+1≤T+o(T). Thus

    log₂(N/r_k(N))≤(n+o(1))T,       c_k=n(2^{n−1}∏_{i=1}^{n−1} κ_{D_i})^{1/n}.

Since 2^{n−1}<k, the product of the factors D_i²/k is

    2^{(n−1)(n−2)} / k^{n−1} ≤ 2^{−(n−1)}.

It follows that c_k≪ℓ^{2B+51}, proving Theorem 1. ∎

## Dependencies and comparisons

The external mathematical ingredients are standard prime number estimates, elementary algebraic number theory including cyclotomic irreducibility, Jensen's formula and Cauchy estimates, the determinant bound of Hadamard, the integral curve estimate in §9.1, and the following lower bound on logarithmic Mahler measure.

[V] P. Voutier, An effective lower bound for the height of algebraic numbers, Acta Arith. 74 (1996), Theorem on p. 83, with normalization on p. 81. https://matwbn.icm.edu.pl/ksiazki/aa/aa74/aa7417.pdf

Compare K. O'Bryant, Sets of integers that do not contain long arithmetic progressions, Electron. J. Combin. 18 (2011), Paper 59, Corollary 1. https://arxiv.org/abs/0811.3057. For modular Rankin stages see J. Candido, https://doi.org/10.5281/zenodo.24666488, and the informal notes by anywheredoor, https://gist.github.com/anywheredoor/8bbdda65f3429dfae790d46204f72688.

The rational approximation arguments also use standard facts about resultants, the Gauss norm over the p-adic numbers, Chinese remaindering, and the structure of units modulo prime powers. The curve estimate in §9.1 is that of G. Binyamini, R. Cluckers and D. Novikov, Theorem 2, formula (27), https://arxiv.org/abs/2302.04209v2.

### Scope and provenance

The argument gives an upper bound on the growth of admissible lower-bound constants as the progression length increases. The large final multiplier in §11 is chosen before taking N to infinity. The construction makes no effective numerical assertion in a range where k varies with N.

The normalizations and references above are for comparison and attribution. No claim of priority is made.

## Acknowledgments and status

The author credits GPT-6.3 Astra (OpenAI) and Claude Fable 5.2 (Anthropic) as AI research assistants. The arguments have received model-assisted checks. Expert review remains open.
