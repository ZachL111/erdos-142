# Logarithmic Fourier mixing from expansion of all subsets

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

Natural logarithms. The independent-sum argument below uses Shannon entropy of finite random variables. No bound on the exponent of the group or the size of its least prime factor is needed for the general result.

**Summary.** A probability law on a finite abelian group whose subsets have sufficiently many pair sums has a bounded Fourier moment at order logarithmic in its log density cap. This order is optimal up to constants, even on groups of prime order. For every fixed progression length, near-maximal progression-free sets satisfy the hypothesis. For these sets the result concerns sums of many independent samples. The extremal size itself remains undetermined.

First we state the Fourier bound, then prove the entropy lemma used to pass between scales. The proof of the bound follows in §§1–6. Section 7 gives the progression application and §8 an example showing the limits of the general hypothesis.

## Main theorem

Let G be any finite abelian group of order P, let $`\mu`$ be a probability law on G, and suppose that for fixed $`B\ge1,\ 0<c_0\le1`$,

```math
         |E+E|\ge c_0 P \mu(E)^B \qquad(E\subseteq G).                    \tag{1}
```

Put $`L=\log(P\|\mu\|_\infty)`$. For complex $`f`$ of modulus at most one write
$`\widehat{f\mu}(\gamma)=\sum_x f(x)\mu(x)\gamma(x)`$.
There is a constant C depending only on $`c_0,B`$ such that for every $`s\ge1`$, with empty levels read as log size minus infinity,

```math
 \log\big|\{\gamma:|\widehat{f\mu}(\gamma)|\ge e^{-s}\}\big|
       \le C s [1+\log(1+L/s)] .                                         \tag{2}
```

For every real $`q\ge C\log(2+L)`$,

```math
                 \sum_{\gamma\in\widehat G}|\widehat{f\mu}(\gamma)|^q
                    \le C.                                              \tag{3}
```

If P is prime and sufficiently large in terms of $`c_0,B`$, for $`f=1`$ the sum excluding the trivial character is at most $`C\exp(-q/C)`$, after a possible increase of C.

For every fixed $`k\ge3`$, (1) holds for the uniform law on any subset of $`[N]`$ of cardinality at least $`c_1 r_k(N)`$ with bounded maximum degree in nonconstant k-term arithmetic progressions, embedded in a prime group of order $`4N<P\le8N`$. See §7. This is a structural bound only. It does not give the asymptotic equivalent of the extremal size.

## Independent-sum lemma

Let G be a finite abelian group. Given a pair $`(X,Z)`$ with X in G and Z a finite label define

```math
        u_n(Z)=\frac1n H(X_1+\cdots+X_n\mid Z),
```

where the copies are independent **given the same label** with law $`\mathcal L(X\mid Z)`$. For universal constants $`C,c>0`$, any integers $`1\le n\le p`$ admit a finite refinement W of Z with the original joint law of $`(X,Z)`$ preserved and

```math
 \begin{split}
 I(X;W\mid Z)&\le [1+C(n/p)^c]u_n(Z),\\
 u_p(W)&\le C(n/p)^c u_n(Z).
 \end{split}\tag{A1}
```

Thus up to a small relative error the entropy lost in the n-term sum can be retained on cells whose independent p-term sums have very small entropy per input. The cells need not be disjoint as subsets of G. W can use channel randomness.

### A transport comparison with a linear penalty

Fix a marginal law of U in G and an integer $`m\ge1`$. For a coupling with a group element B write

```math
 i=I(U;B),\quad z=I(U;B+U),\quad \Delta=z-i=H(B+U)-H(B).
```

Minimize

```math
            z+2i+\frac{H(B)}{m}
```

over such couplings and denote the minimum by F. It is attained by compactness.

At a minimizer take copies $`U_1,\ldots,U_m`$ independently of one another and of U conditional on B, with common law $`\mathcal L(U\mid B)`$. Let $`B_j=B+\sum_{l\le j}U_l`$, starting at B, and use $`i_j,z_j`$ for the information terms for $`B_j`$. Put $`e=i-i_1\ge0`$, nonnegative since $`U,B,B_1`$ form a Markov chain. Then

```math
        z_j\le z+je,\qquad H(B_{j+1})-H(B_j)=z_j-i_j.                  \tag{A2}
```

Indeed reveal $`A=B+U`$ and the j copies, determining $`B_j+U`$. Their extra information about U is at most

```math
 I(B;U_1,\ldots,U_j\mid A)
 \le\sum_{l=1}^j[H(U_l\mid A)-H(U_l\mid B)]=je
```

by conditional independence and exchangeability with U given B. For the second formula the pair $`(B_j,U)`$ has the same law as $`(B_j,U_{j+1})`$.

Comparison with the competitor $`B_1`$ gives

```math
             0\le e\le \Delta/m\le z/m.
```

Therefore $`z_j\le2z`$ through step m. In particular at this label B one has

```math
 I(U;B)\le F/2,\qquad
 \frac{H(\sum_{l=1}^m U_l\mid B)}{m}\le \frac{H(B_m)}m
                      \le H(B)/m+2z\le 2F.                             \tag{A3}
```

Now suppose a list $`V_1,\ldots,V_m`$ has a fixed sum and each entry has law U. Let

```math
                   D=m H(U)-H(V_1,\ldots,V_m).
```

The sum $`S_j`$ of its first j positions is determined by both that prefix and its complement, so $`H(S_j)\le I(\text{prefix};\text{complement})\le D`$. Test F with $`U=V_{j+1}, B=S_j`$, for $`0\le j<m`$. The increments $`\Delta`$ telescope to zero. The i terms add to at most D by data processing and the chain rule. Since $`z+2i=\Delta+3i`$, averaging proves

```math
                         F\le 4D/m .                                   \tag{A4}
```

### A posterior on one scale

Fix Z and abbreviate $`u_j=u_j(Z)`$. The conditional sum entropies $`j u_j`$ have nonincreasing increments, as adding independent noise to the observation of one summand only decreases its mutual information at each fixed label. In particular $`u_j`$ is nonincreasing. Take m independent copies conditional on Z and observe their sum S. The information $`I=I(X_1;S\mid Z)`$ equals the m-th increment. Thus

```math
                    0\le u_m-I\le 2(u_m-u_{2m}) .
```

The lower inequality follows by averaging all increments through m, and the upper by comparing to the average of the next m increments.

Given $`Z,S`$, the list has a fixed sum and exchangeable conditional law. The average D in the transport comparison is exactly $`m(u_m-I)`$, by the entropy chain rule and conditional independence before observing S. Apply (A3)–(A4) in each such fibre to the marginal of the first position. With $`Z'=(Z,S,B)`$ and $`X=X_1`$, writing $`d_m=u_m-u_{2m}`$, this yields

```math
 I(X;Z'\mid Z)\le I+2(u_m-I)\le u_m+2d_m,\qquad
                u_m(Z')\le 8(u_m-I)\le16d_m .                         \tag{A5}
```

The new independent draws in $`u_m(Z')`$ are from the resulting conditional marginal, with a common value of all the labels, as required.

### Iteration

Let $`u=u_n(Z)>0`$, as the case $`u=0`$ follows from monotonicity. Fix $`0<\epsilon\le 1/2`$. First, for some dyadic multiple $`m=2^j n,\ 0\le j\le C_0\log(2/\epsilon)`$, we have

```math
                  100d_m\le u-u_m+\epsilon u .
```

Otherwise the positive quantity $`u-u_m+\epsilon u`$, initially $`\epsilon u`$ and always at most $`(1+\epsilon)u`$, increases by a factor greater than $`1+1/100`$ at every doubling. Use (A5) at this m.

For any current label and arity l with rate v, at some $`m'\in\{2^j l:0\le j<64\}`$ the drop at doubling is at most $`v/64`$, by telescoping. Using (A5) there and replacing the current label and arity by its output and $`m'`$ costs at most $`2v`$ in conditional entropy and brings the rate to at most $`v/4`$. Thus after the first step at m, these further steps together cost at most $`(8/3)16d_m`$ in conditional entropy, even summed indefinitely. The total information cost of every finite iteration is at most

```math
                 u_m+2d_m+(8/3)16d_m\le (1+\epsilon)u.
```

After $`O(\log(2/\epsilon))`$ further steps the rate is at most $`\epsilon u`$, and the final arity is at most $`n(2/\epsilon)^{C_1}`$ for an absolute $`C_1`$. All intermediate labels can be retained, so the information costs add exactly. For sufficiently large $`p/n`$ take $`\epsilon=2(n/p)^{1/C_1}`$ and pass to p by monotonicity. For bounded $`p/n`$ enlarge C and take $`W=Z`$. This proves (A1).

## 1. A preliminary estimate

For $`t\ge0`$ define $`K(t)`$ to be the supremum of $`h/s`$ over all data as above with $`L\le s e^t`$, where $`\Gamma=\{\gamma:|\widehat{f\mu}(\gamma)|\ge e^{-s}\}`$ is nonempty and $`h=\log|\Gamma|`$. Parseval gives $`K(t)\le 2+e^t`$. We first show

```math
                    K(t)\le \exp(C_0\sqrt{1+t}).                        \tag{4}
```

For any law $`\nu\ll\mu`$ with relative entropy $`d=D(\nu\Vert\mu)`$, we can couple two copies $`Y,Y'`$ of $`\nu`$ so that

```math
                      H(Y+Y')\ge\log P-C_1(1+d).                      \tag{5}
```

First suppose $`\nu\le e^a\mu`$. Start with residual row demands $`\nu`$. At total residual $`b=2^{-j}`$ insert a symmetric nonnegative matrix of mass $`b/2`$ with row sums at most the residual demands and total contribution to each sum at most
$`T=C_2 e^{Ba} b^{1-B}/P`$.
Indeed, maximize the inserted mass up to $`b/2`$. If it is smaller, the rows with positive remaining demand form E of $`\mu`$-mass at least $`be^{-a}/2`$. Every element of $`E+E`$ receives T, as otherwise a symmetric entry pair or a diagonal can increase. This contradicts (1) for $`C_2`$ large. Subtract row sums and continue. The matrices sum to the required coupling with output, conditional on the step, of maximum mass $`\le 2T/b`$. Averaging the entropy lower bounds gives deficit $`O(1+a)`$.

For general $`\nu`$ choose a common bin $`J=\lfloor\log(\nu(Y)/\mu(Y))\rfloor`$ with its correct probabilities $`w_j`$, and couple the conditional laws by this construction. One has $`\mathbf E|J|\le d+2`$, since $`x\log(1/x)\le1/e`$ on the range $`0<x\le1`$ controls the expected negative part of the log ratio. Thus $`H(J)=O(1+d)`$ by comparison with probabilities proportional to $`e^{-|j|}`$. The bound in bin j uses $`a=j+1-\log w_j`$ with average at most $`d+1+H(J)`$, proving (5).

For a large integer n tilt $`\mu^{\otimes n}`$ by an arbitrary nonnegative function of the total, normalized to mean one. Write $`X_i`$ for the resulting exchangeable tuple, $`S_j`$ for its partial sums, and

```math
 b_j=D(\mathcal L(X_1,\ldots,X_j)\Vert\mu^{\otimes j}),\quad b=b_n,\quad
 D_j=\log P-H(S_j),\qquad E_j=D_j-b_j .
```

Take $`b_0=0`$. The increments $`d_j=b_{j+1}-b_j`$ are nondecreasing by exchangeability and the entropy chain rule, so $`d_j\le b/(n-j)`$. Since
$`H(S_{j+1})\ge H(S_j\mid X_{j+1})\ge H(S_j)-d_j`$,
the $`E_j`$ decrease, starting at $`E_1\le L`$.

Put $`V=S_r,\ W=S_{2r}-S_r,\ T=V+W`$ for $`2r\le n/2`$. Given the first $`2r`$ entries, the law of $`X_{2r+1}`$ depends only on T by the form of the tilt. Apply (5) to this conditional law, taking the coupled pair independently of the blocks given T. The input divergence averages to $`d_{2r}`$. Both $`V+Y,W+Y'`$ have law $`S_{r+1}`$.

The sum of the outputs has entropy at least $`H(Y+Y'\mid T)`$. Given this sum, the first output has entropy at least $`H(V\mid T)`$ by conditioning further on $`T,Y,Y'`$. Therefore

```math
  2H(S_{r+1})\ge\log P-C_1(1+d_{2r})+2H(S_r)-I(V;W)-H(S_{2r}).
```

The information $`I(V;W)`$ is at most $`b_{2r}-2b_r`$ by data processing from the two blocks. Rearranging and using $`b_r\ge0`$ gives

```math
               E_{2r}\le 2(E_r-E_{r+1})+C_1(1+2b/n).
```

Set $`F_j=(E_j-C_1(1+2b/n))_+`$. By monotonicity $`F_{2r}\le2(F_r-F_{r+1})`$. Whenever $`4a\le n/2`$, averaging over $`a\le r<2a`$ gives $`F_{4a}\le2F_a/a`$. Starting at $`F_1\le L`$ and iterating through powers of four yields

```math
         D_n-2b\le C_1+ L\exp(-c_2\log^2 n)
```

for an absolute $`c_2>0`$ and sufficiently large n. Indeed the product up to $`4^j`$ is $`2^j 4^{-j(j-1)/2}`$, with $`j=\lfloor\log_4(n/2)\rfloor`$, and $`2C_1 b/n\le b`$.

Use the tilt $`P_n(S_n)/\sum_x P_n(x)^2`$ with $`P_n=\mu^{*n}`$. The output law is $`P_n^2/\sum_xP_n(x)^2`$, and $`D_n-2b=\log(P\sum_xP_n(x)^2)`$ by direct substitution. Since $`|(f\mu)^{*n}|\le P_n`$, Parseval gives

```math
       h-2ns\le\log\sum_\gamma|\widehat{f\mu}(\gamma)|^{2n}
                        \le C_1+L\exp(-c_2\log^2 n).
```

Take $`n=\lceil\exp(C_3\sqrt{1+t})\rceil`$ with $`C_3`$ large to obtain (4).

## 2. Entropy at a smaller value of L

Fix data contributing to $`K(t)`$, with $`h>0`$. Suppose $`(X,W)`$ is a labeled law on $`\Gamma`$, and at arity p the conditional rate of the independent-sum lemma is $`u_p(W)`$. For every $`0<\delta<1`$, put $`t'=\max(0,\log(ph/s))`$. Then

```math
 H(X\mid W)\le (1+\delta)s K(t')+\log 2
                         +\frac{h}{2\delta s}u_p(W).                   \tag{6}
```

The same holds on $`-\Gamma`$ by reflection.

Fix $`W=w`$, and take Y to be the sum of $`p-1`$ independent further samples from that conditional law, independent of X. Write $`\psi,\phi`$ for the nonnegative square roots of the mass functions of Y and $`Y+X`$ on the dual. Let

```math
 u(x)=\sum_\eta\psi(\eta)\eta(x),\qquad
 v(x)=\sum_\eta\phi(\eta)\eta(x).
```

Relative to uniform measure on G the density $`(|u|^2+|v|^2)/2`$ defines a probability R by Parseval, and dominates in modulus the complex density $`u\bar v`$, defining a measure D. Both supports of the coefficients have size at most $`e^{ph}`$, hence $`P\|R\|_\infty\le e^{ph}`$ by Cauchy–Schwarz. The law $`\nu=R*\mu`$ satisfies (1) with unchanged constants, since for every E some translate has $`\mu`$-mass at least $`\nu(E)`$. Its log cap is at most $`ph`$, and $`(f\mu)*D=g\nu`$ with $`|g|\le1`$.

The transform of D at $`\gamma`$ is $`A(\gamma)=\sum_\eta\psi(\eta)\phi(\eta+\gamma)`$, in $`[0,1]`$. By Jensen, for each $`\gamma`$ in the conditional support of X,

```math
 -2\log A(\gamma)\le
 D_{\rm KL}\big(\mathcal L(Y+\gamma)\Vert\mathcal L(Y+X)\big)
```

by writing the sum as an expectation under Y. Averaging the right side over X gives $`I(X;Y+X)`$, bounded by the conditional p-term sum entropy divided by p by decreasing increments. Outside a set of conditional probability at most $`I(X;Y+X)/(2\delta s)`$, the modulus of $`\widehat{g\nu}`$ at X is at least $`e^{-(1+\delta)s}`$. The log size of this good set is bounded by $`(1+\delta)s K(t')`$ if nonempty. On the rest use the original log size h. Reveal the good-set indicator and average over W, obtaining (6).

## 3. Independent sums

Take $`t`$ sufficiently large, $`m=2\lceil e^{t/2}/2\rceil,\ q=\lceil m\sqrt t\rceil`$, and $`p=\lceil q e^{C_4\sqrt t}\rceil`$ for a sufficiently large constant $`C_4`$. There is $`C_5`$ depending only on (1) such that with $`T=t/2+C_5\sqrt t`$ we have for every law of X on $`\Gamma`$ or on $`-\Gamma`$ and every finite label Z,

```math
           u_q(Z)\ge H(X\mid Z)-(1+t^{-1/2})sK(T)-\log 2-h/t .        \tag{7}
```

Indeed (4) gives $`\log(ph/s)\le T`$. Apply the independent-sum lemma at n equal to q, giving W with $`u_p(W)\le C(q/p)^c h`$ and
$`H(X\mid Z)\le H(X\mid W)+u_q(Z)+C(q/p)^c h`$.

Using (6) with $`\delta=t^{-1/2}`$, the error to absorb is at most

```math
         C h(q/p)^c(1+\sqrt t\, h/(2s))\le h/t
```

by (4) and the choice of $`C_4`$. This proves (7).

## 4. From independent draws to an arbitrary preceding sum

Here is a transfer with small relative loss. Suppose for every label Z on a given U that $`u_q(Z)\ge A-I(U;Z)`$. Let $`R\ge2`$ be real. For any coupling with B,

```math
 A\le (1+1/R)\left[ H(B+U)-H(B)+(R+2)I(U;B)+H(B)/q\right].           \tag{8}
```

To see this minimize $`z+(R+1)i+H(B)/q`$ over all couplings at fixed U, in the notation $`z=I(U;B+U)`$, $`i=I(U;B)`$ of the independent-sum lemma. The minimum exists. At a minimizer take $`U_j,B_j,i_j,z_j,e`$ as in the transport comparison. By (A2) and comparison to $`B_1`$,

```math
                   R e\le (z-i)/q\le z/q.
```

Thus by conditioning on B and summing (A2),

```math
 A-i\le u_q(B)\le H(B_q)/q\le H(B)/q+z+qe
                           \le H(B)/q+(1+1/R)z.
```

This proves (8) using the minimum and $`z-i=H(B+U)-H(B)`$.

## 5. The recursion

Choose phases of modulus one so that

```math
  F(x)=|\Gamma|^{-1}\sum_{\gamma\in\Gamma} a_\gamma\gamma(x),\qquad
                   |\mathbf E_\mu f F|\ge e^{-s}.
```

Then $`\mathbf E_\mu|F|^m\ge e^{-ms}`$. Expanding the even moment and applying the triangle inequality gives at least an $`e^{-ms}/2`$ fraction of tuples from $`\Gamma^{m/2}\times(-\Gamma)^{m/2}`$ with sum in

```math
               \Gamma'=\{\gamma:|\widehat\mu(\gamma)|\ge e^{-ms}/2\}.
```

Take $`U_1,\ldots,U_m`$ uniformly on these good signed tuples and put $`B_j=\sum_{l<j}U_l`$. Then, writing $`s'=ms+\log2`$,

```math
 \begin{split}
 \sum_{j=1}^m H(U_j)&\ge H(U_1,\ldots,U_m)\ge mh-s',\\
 \sum_{j=1}^m I(U_j;B_j)&\le s',\qquad H(B_j)\le m h,\\
 H(B_{m+1})&\le \log|\Gamma'|\le s'K(t/2).
 \end{split}
```

The information estimate follows by replacing $`B_j`$ by the full prefix, and the last inequality uses $`L/s'\le e^t/m\le e^{t/2}`$.

Apply (8) with $`R=\sqrt t`$ to each coupling $`U_j,B_j`$, using (7) with $`A=H(U_j)-(1+t^{-1/2})sK(T)-\log2-h/t`$. Sum and divide by m to obtain

```math
 h-s'/m-(1+t^{-1/2})sK(T)-\log2-h/t
 \le(1+t^{-1/2})\left[(s'/m)K(t/2)+(\sqrt t+2)s'/m+mh/q\right].
```

Divide by s, absorb terms $`O(h/(s\sqrt t))`$ on the left and take the supremum. The case $`h=0`$ cannot cause a violation. Since $`s'\le ms(1+1/m)`$ and K is nondecreasing, for some $`C_6`$ we have

```math
 K(t)\le 2(1+C_6/\sqrt t)\,K(t/2+C_5\sqrt t)+C_6\sqrt t .               \tag{9}
```

Choose $`C_7`$ with $`(\sqrt2-1)C_7>2C_5+3C_6`$. For $`t\ge t_0`$ sufficiently large, $`K(t)\le D(t-C_7\sqrt t)`$ for a suitable $`D\ge1`$. Indeed take $`t_0>4C_7^2`$ so (9) holds and $`T\le3t/4`$ there, and choose D for $`[t_0,2t_0]`$ by Parseval. For $`t\ge2t_0`$ we have $`T\ge t_0`$. If the bound holds at T, (9) gives

```math
 K(t)\le D[t+(2C_5+3C_6-\sqrt2 C_7)\sqrt t]\le D(t-C_7\sqrt t).
```

The induction is finite for any t by the factor $`3/4`$. Below $`t_0`$ use Parseval again. Thus $`K(t)\ll 1+t`$, proving (2).

## 6. Summability

We begin with $`f=1`$. There are only $`O(1)`$ characters in $`D=\{\gamma:|\widehat\mu(\gamma)|\ge .99\}`$. Indeed choose phases so that the average of $`a_\gamma\gamma(x)`$ over D has $`\mu`$-mean at least .99 and real. Let E be the set where its real part is at least .95, so $`\mu(E)\ge .8`$. On E the mean squared distance of these unit numbers to one is at most .1. Thus at every $`x+y\in E+E`$ the mean squared distance of $`a_\gamma^2\gamma(x+y)`$ to one is at most .4. The corresponding average has real part at least .8 there. By (1) this holds on a positive fraction of G. Its squared norm under uniform measure is $`1/|D|`$ by orthogonality, proving the claim.

Among the remaining nonzero coefficients, use bands $`j\le -\log|\widehat\mu|<j+1`$ for integers $`j\ge0`$. The count per band is at most $`\exp(C_8(j+1)\log(2+L))`$ by (2). Using .99 in the zeroth band and summing a geometric series for $`j\ge1`$ proves (3) for $`f=1`$. At even q domination by the positive convolution and Parseval give (3) for every f as in §1. For real q decrease to an even integer and use monotonicity, increasing C as needed.

For prime P sufficiently large there is a uniform gap from one on every nontrivial $`\widehat\mu`$. Otherwise the identity
$`\mathbf E_\mu |\gamma-w|^2=2(1-|\widehat\mu(\gamma)|)`$
with w its phase puts at least half the mass in an arbitrarily short fixed arc. Sums from those points have phases in an arc of twice that length. Injectivity of the nontrivial character bounds their number by twice the arc length in turns times P plus two, contradicting (1). Apply the gap to half of the exponent and (3) to the other half.

## 7. Progression application

Fix $`k\ge3,\ c_1>0`$ and an integer $`\Delta\ge0`$. Write $`R(l)=r_k(l)`$ for the largest size of a subset of $`[1,l]`$ containing no nonconstant k-term arithmetic progression. Let $`A\subseteq[1,N]`$ have $`|A|\ge c_1 R(N)`$ and at most $`\Delta`$ such progressions through each point, counting each increasing progression once. Embed in the group modulo a prime $`4N<P\le8N`$ and let $`\mu`$ be uniform on A. We prove (1) with $`B=2`$, with constants allowed to depend on $`k,\Delta,c_1`$.

For positive integers $`l,D`$ one has $`R(2lD)\ge R(l)R(D)`$. Take $`x+2ly`$ with x in a free set in $`[1,l]`$ and y in a free set in $`[0,D-1]`$. Consecutive second differences of x in a progression would vanish modulo $`2l`$, hence in the integers by size. Those of y must then vanish as well, forcing both sequences constant.

For $`E`$ with $`\beta=\mu(E)>0`$, color $`E\cap A`$ greedily with $`\Delta+1`$ colors, avoiding the color of an otherwise monochromatic edge at the last point colored. Obtain a free set $`S\subseteq E\cap A`$ of size at least $`c_1\beta R(N)/(\Delta+1)`$. Put $`D=3^j`$ for the smallest nonnegative integer j with $`2^j\ge8(\Delta+1)/(c_1\beta)`$. The j-digit ternary vectors with entries zero or one form a set free of three-term progressions by the absence of carries, so $`R(D)\ge2^j`$ after translation. Also $`D\ll\beta^{-\log_2 3}\ll\beta^{-2}`$.

Let $`l=\lfloor N/(2D)\rfloor`$. When $`l=0`$, $`|E+E|\ge1\gg N/D`$. Otherwise the product inequality gives $`|S|\ge8R(l)`$. If $`|S+S|<l/100`$, choose a uniformly random nonzero multiplier a modulo P. Delete a point x from S if for some $`s\in S+S,\ s\ne2x`$, one has $`a(s-2x)=il\pmod P`$ with $`0<|i|<2P/l`$. The expected fraction lost is at most
$`4P|S+S|/(l(P-1))<.08`$.
Keep a choice retaining at least nine tenths. Map the remaining points to the least nonnegative residue of ax modulo P, reduced in turn modulo l. If three images have vanishing second difference modulo l, the three intermediate representatives have second difference $`il`$ of absolute value less than $`2P`$. A nonzero original second difference has absolute value below P, and would therefore imply deletion of its middle point.

This proves that images reflect consecutive second-difference relations, including for repeated points. In particular they are distinct by testing the triple $`(x,x,y)`$. The image is a progression-free set on l integers of size greater than $`R(l)`$, impossible. Thus $`|E+E|\ge l/100\gg N/D\gg N\beta^2`$, as claimed.

In particular for $`q\ge C\log(2+L)`$ independent samples from A, the law of the sum in the prime group has pointwise relative error at most $`C e^{-q/C}`$ from uniform by Fourier inversion. The same holds if the summands are from different such sets and multiplied by arbitrary nonzero scalars, using the maximum L, uniform constants and Hölder's inequality on the nontrivial characters. For these sets $`\log(2+L)=O(\log\log N)`$ as N tends to infinity. This result addresses long sums. It does not bound the error for a fixed small number of positions as N grows.

## 8. Sharpness of the moment order

For each sufficiently large integer d take any odd integer $`r\ge e^{2d}`$, $`N=r^d`$, $`m=(r+1)/2`$, and any prime $`4N<P\le8N`$. In $`[1,N]`$ put

```math
 A=\left\{1+\sum_{\ell=1}^d x_\ell r^{\ell-1}:0\le x_\ell<m\right\},
 \qquad \mu=\text{uniform law on }A\text{ modulo }P .
```

Then $`L=\log(P\|\mu\|_\infty)=d\log 2+O(1)`$. On choosing $`r`$ nearest odd above $`e^{2d}`$, $`L\asymp\sqrt{\log N}`$. For every E with $`\beta=\mu(E)>0`$, $`b=\log(1/\beta)`$,

```math
 \log\frac{P}{|E+E|}
 \le b+\log 8+(\log 2)\min\{d,(b+1)/d\}.                              \tag{10}
```

In particular $`\mu`$ satisfies a bound of the form $`b+C\sqrt{1+b}`$ on the right with absolute C, and (1) with any fixed $`B>1`$ and suitable $`c_0(B)>0`$. For $`1\le s\le d`$,

```math
 \log|\{\gamma:|\widehat\mu(\gamma)|\ge e^{-s}\}|
                  \gg s[1+\log(1+L/s)].                                \tag{11}
```

For each fixed $`0<\epsilon<1`$, uniformly in real $`1\le q\le(1-\epsilon)\log L/\log(\pi/2)`$,

```math
                 \sum_{\gamma\ne0}|\widehat\mu(\gamma)|^q\longrightarrow\infty
                   \quad\text{as }d\to\infty.                           \tag{12}
```

Hence the order in the main theorem is sharp up to constants for the hereditary hypothesis. Already the pointwise mixing conclusion for general such laws fails at these orders for the sum of half positive and half negative copies at even q, by Fourier inversion at zero. These examples have many progressions and impose no corresponding obstruction for the AP-free hypothesis.

### Compression and boundary

Intersect E with A and omit the translation by one. The digit set is a subset of $`\{0,\ldots,m-1\}^d`$ of size $`\beta m^d`$, with sums faithful in the integer lattice by $`2m-2=r-1`$ and $`P>N`$. Compress every nonempty fibre parallel to a given axis to the initial interval of its cardinality. This cannot increase the sumset size. Indeed for any sum of base points of the complementary coordinates, the new fibre size is the largest $`a+b'-1`$ over participating pairs of nonempty fibres of sizes $`a,b'`$, since all their sum intervals start at zero. The old size is at least this because any two nonempty finite sets of integers of these sizes have at least $`a+b'-1`$ sums by ordering. Compressing a different axis preserves downward closure in every previously compressed axis by fibre inclusion. Thus after d compressions the resulting set D is a coordinate downset.

For $`x\in D`$, all $`2x-a`$ with each $`a_i\in\{0,1\}`$ and $`a_i\le x_i`$ lie in $`D+D`$. These sums determine x by coordinatewise upward rounding after halving. With W the number of zero coordinates, we obtain

```math
 |E+E|\ge 2^d\beta m^d\,\mathbf E_D 2^{-W}
             \ge N\beta\, 2^{-\mathbf E_D W}.
```

Under the full uniform box W has the binomial law $`\operatorname{Bin}(d,1/m)`$, so

```math
 \mathbf E_D e^{dW}\le e^b (1+(e^d-1)/m)^d\le e^{b+1}
```

for large d by the lower bound on r. Thus $`\mathbf E_D W\le\min\{d,(b+1)/d\}`$, proving (10). The minimum is at most $`\sqrt{1+b}`$, giving the consequences by the elementary sublinearity of the square root. The range $`B>1`$ for growing L is necessary since singletons force $`L=O_{c_0}(1)`$ when $`B=1`$.

### Fourier lower bounds

For $`a=(a_1,\ldots,a_{d-1})\in\{-1,0,1\}^{d-1}`$, set

```math
       \alpha=\sum_{i=1}^{d-1}a_i/r^i,\qquad
       \gamma(a)=\lfloor P\alpha+1/2\rfloor\pmod P .
```

The $`\alpha`$'s are distinct modulo one and separated by at least $`r^{1-d}`$, since scaling by $`r^{d-1}`$ gives integers with unique balanced digits. Hence the rounded characters are distinct. For $`e(y)=\exp(2\pi i y)`$ the modulus of the coefficient factors as the product over $`\ell=1,\ldots,d`$ of

```math
                |\mathbf E_{0\le x<m}e(x r^{\ell-1}\gamma(a)/P)|.
```

At $`\ell=d`$ the unrounded phase is integral. The error in the average from rounding is at most $`2\pi\cdot (r-1)/4 \cdot r^{d-1}/(2P)\le\pi/16`$. For $`\ell<d`$ compare with $`e(x a_\ell/r)`$. Earlier digits have integral contribution, and later digits cost at most $`1/(r(r-1))`$ in turns per unit x. Rounding costs at most $`1/(8r^2)`$ per unit x. The error in this factor is therefore $`O(1/r)`$, uniformly in a. The model modulus is 1 at $`a_\ell=0`$, and otherwise

```math
             \frac{\sin(\pi m/r)}{m\sin(\pi/r)}=\frac2\pi+O(1/r).
```

Writing j for the number of nonzero digits, the product is at least

```math
     (1-\pi/16)(1-O(1/r))^{d-1}(2/\pi)^j\ge \tfrac34 (2/\pi)^j .
```

The lower bound is at least $`e^{-s}`$ for $`1\le j\le s`$. Taking $`j=\min(\lfloor s\rfloor,\lfloor(d-1)/2\rfloor)`$ gives $`2^j\binom{d-1}j\ge(2(d-1)/j)^j`$ characters, proving (11). Summing all positive j yields

```math
     \sum_{\gamma\ne0}|\widehat\mu(\gamma)|^q
              \ge (3/4)^q\big[(1+2(2/\pi)^q)^{d-1}-1\big].
```

For the specified q this grows at least as $`\exp(c_\epsilon d^\epsilon-O(\log d))`$, proving (12).

## Scope and verification

The examples establish sharp order for the general expansion hypothesis, with no assertion of sharpness for progression-free sets. The combinatorial application is uniform for every fixed k, but it does not identify $`r_k(N)`$ up to relative error tending to zero. The proof is theoretical and uses no numerical certificates.

The entropy and Fourier arguments use the chain rule, data processing, Jensen's inequality, finite Fourier inversion and Parseval. The prime interval uses Bertrand's postulate. All specialized ingredients, including the compression argument, are proved here. The general variational method for additive entropy was influenced by Rushil Raghavan, [Improved Bounds for the Freiman–Ruzsa Theorem](https://arxiv.org/abs/2512.11217), Proposition 3.1.

## Acknowledgments and status

The author credits GPT-6.3 Astra (OpenAI) and Claude Fable 5.2 (Anthropic) as AI research assistants. The arguments have received model-assisted checks. Expert review remains open.
