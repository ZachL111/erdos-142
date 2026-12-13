# A logarithmic saving in the rank cost of Roth's theorem

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

**Scope and earlier work.** This note gives a separate proof of an intermediate bound. For the stronger estimate at every fixed exponent below $`1/4`$, see [Repeated smoothing](../repeated-smoothing/repeated-smoothing.pdf). B. C. Kiral's *Removing a Logarithmic Loss in a Bound for Roth's Theorem* announced the same sixth-root estimate with a similar energy split on 29 November 2026. [Zenodo record 24643030](https://doi.org/10.5281/zenodo.24643030) was withdrawn on 2 December 2026. Its [removal notice](https://zenodo.org/api/records/24643030) supplies no mathematical explanation. We make no priority claim and give the proof independently of that manuscript.

## Statement and method

For an integer $`n\ge 3`$ write $`r_3(n)`$ for the largest cardinality of a subset of $`\{1,\ldots,n\}`$ with no nonconstant three-term arithmetic progression.

**Theorem A.** There is an absolute $`c_*>0`$ such that

```math
 r_3(n)\le n\exp\big(-c_*(\log n)^{1/6}\big) \qquad(n\ge3).
```

We follow the density increment proof of [R, Section 4](https://arxiv.org/pdf/2603.27045v3) and give the technical details to specify the constants and normalizations. The refinement consists in keeping the Fourier mass supplied by the almost-periods. If this mass is large, so is the density gain. If it is small, the large spectrum of a sifted set already supports enough mass for a cheaper increment. This trades one logarithm in the final rank against the logarithm in the radius cost.

All logarithms are natural unless a base is written. Constants suppressed by $`\ll`$ and $`O(\ )`$ are absolute. The proof uses finite Fourier analysis, elementary estimates, and the arguments below. The references identify sources and related lemmas.

## A1. Conventions and elementary geometry

Let $`G`$ be a finite abelian group of odd order $`M`$. Write $`\beta_C=|C|/M`$, $`\mu_C=1_C/\beta_C`$ for a nonempty set $`C`$, and $`\mathbb E`$ for uniform average on $`G`$. A probability density has mean one. Define

```math
 f*g(x)=\mathbb E_y f(y)g(x-y),\quad f\circ g(x)=\mathbb E_y f(y)g(y+x),\quad
 \widehat f(\chi)=\mathbb E_x f(x)\overline{\chi(x)} .
```

Thus $`\mu_X\circ\mu_Y`$ is the density of $`y-x`$ with $`x\in X,y\in Y`$ chosen independently and uniformly. We use real-valued spatial functions, and counting measure in the dual. The Fourier transforms of $`f*g,f\circ g`$ are $`\widehat f\widehat g,\overline{\widehat f}\widehat g`$. For a density $`P`$, $`\|f\|_{p(P)}^p=\mathbb E P|f|^p`$.

Use $`B=B(\Gamma,r)=\{x:|1-\chi(x)|\le r\ \forall\chi\in\Gamma\}`$, $`d=|\Gamma|\ge1`$, $`B_t=B(\Gamma,tr)`$. Radii of hosts are positive and at most one. We have $`B_s+B_t\subset B_{s+t}`$, and the automorphism $`x\mapsto 2x`$ takes $`B`$ to a Bohr set of rank $`d`$ and radius $`r`$ by replacing each frequency with $`x\mapsto\chi(x/2)`$. It commutes with dilation of the radius. Write $`2\cdot B`$ for that image, distinct from $`B_2`$.

The volume estimate $`\beta_B\ge(r/8)^d`$ follows by partitioning each unit circle into $`\lceil 2\pi/r\rceil`$ arcs of angular length at most $`r`$ and subtracting a fixed element of a largest cell of the resulting partition of $`G`$. Also $`|B|\le 8^d |B_{1/2}|`$ by the same argument on $`B`$, since the angular interval per character has length $`4\arcsin(r/2)\le\pi r`$ and splitting it into eight pieces suffices.

Call $`B`$ regular if

```math
 1-100d|u|\le |B_{1+u}|/|B|\le1+100d|u|\qquad(|u|\le1/(100d)).
```

Some $`B_t`$, $`1/2\le t\le1`$, is regular. Indeed $`b(s)=\log|B_{\exp s}|`$ is increasing in the weak sense on $`[-\log 2,0]`$, with variation at most $`d\log 8`$. If every $`s\in[-0.60,-0.10]`$ fails the condition, choose at each such point a violating $`u`$, and write $`h=\log(1+u)`$. Then $`|b(s+h)-b(s)|\ge 50d|u|\ge 48d|h|`$, using $`\log(1+v)\ge v/2`$ on $`[0,1]`$ and $`-\log(1-v)\ge v`$ on $`[0,1)`$. The open intervals centered at $`s+h/2`$ of length $`2|h|`$ cover this compact segment and lie within the domain of $`b`$. Choose a finite subcover and greedily select longest remaining intervals, deleting those meeting each selection. The selected intervals are disjoint, and their triples cover the segment. Their total length is at most $`(\log 8)/24`$ by monotonicity, impossible as $`3(\log 8)/24<1/2`$.

In particular $`B'\prec_t B`$ will mean a regular $`B_s`$ with $`s\in[t/2,t]`$. If $`B`$ is regular and $`z\in B_u`$, $`0<u\le 1/(100d)`$, then

```math
 \|\mu_B(\cdot+z)-\mu_B\|_1\le200du
 \tag{A1}
```

by containment of both sets in $`B_{1+u}`$ and equality of their sizes.

## A2. A local spectral lemma

Here is a proof of the needed form of local Chang, in the spirit of [Sanders, Proposition 4.2](https://arxiv.org/pdf/math/0605520) and [Schoen–Sisask, Proposition 5.3](https://arxiv.org/pdf/1408.2568). It uses only the regularity convention of A1.

Suppose $`Y\subset B`$ has relative density $`\xi>0`$ in a regular Bohr set of rank $`d`$ and radius $`r`$. For $`0<\delta,\nu\le1`$, put $`R=\delta^{-2}\log(2/\xi)`$. Then some regular Bohr set $`B_*`$ of rank at most $`d+O(R)`$ and radius between $`c_1 r\nu/(d^2 R)`$ and $`r`$, for an absolute $`c_1>0`$, satisfies

```math
 |1-\chi(z)|\le\nu \quad (z\in B_*,\ |\widehat{\mu_Y}(\chi)|\ge\delta).
 \tag{A2}
```

To see this, let $`m=\lceil32R\rceil`$, $`H\prec_{1/(100dm)}B`$, $`C=B_{1+1/(100d)}`$, and $`P=\mu_C*\mu_H^{*m}`$. For $`x\in B`$ we have $`P(x)=1/\beta_C\ge1/(2\beta_B)`$ by support and regularity. Write $`Q=\{\chi:|\widehat{\mu_H}(\chi)|\ge1/2\}`$, and take a maximal subset $`\Lambda`$ of $`\{\chi:|\widehat{\mu_Y}(\chi)|\ge\delta\}`$ such that no nonempty product of distinct members to powers $`\pm1`$ belongs to $`Q`$.

If $`\Lambda`$ has at least $`m`$ elements, take $`m`$ of them, and choose unit complex numbers $`a_\chi`$ such that $`\mathbb E_{y\in Y}\Re(a_\chi\chi(y))\ge\delta`$. Form

```math
 T(x)=\prod_{\chi}(1+t\Re(a_\chi\chi(x))),\qquad t=\delta/2 .
```

All terms other than the empty term in the expansion have expectation of modulus at most $`2^{-m}`$ against $`P`$ before their scalar coefficients. Thus $`\mathbb E PT\le 1+2^{-m}(1+t)^m\le 2`$. On the other hand $`\log(1+w)\ge w-w^2`$ for $`|w|\le1/2`$, so Jensen gives

```math
 \mathbb E PT \ge(\xi/2)\mathbb E_{Y} T\ge(\xi/2)\exp(m\delta^2/4)>2 .
```

Hence $`|\Lambda|<m`$. By maximality and symmetry of $`Q`$, each desired character belongs to $`Q`$ times a signed product of a subset of $`\Lambda`$. For $`z\in H_{\nu/(800d)}`$, (A1) gives $`|1-\chi(z)|\le\nu/2`$ for $`\chi\in Q`$ by Fourier transformation of the translate difference. Requiring in addition $`|1-\chi(z)|\le\nu/(2m)`$ on $`\Lambda`$ proves (A2) by the triangle inequality. Use the minimum of the two radii on the union of frequencies and regularize, losing at most a factor two. Since $`m\asymp R`$, this gives the claimed radius.

## A3. Almost-periods including the small support case

We record the form of [Schoen–Sisask, Theorem 5.1](https://arxiv.org/pdf/1408.2568) allowing arbitrary ratios of sizes. Suppose $`U,V,L,Z`$ are nonempty, $`|U+Z|\le K|U|`$, $`k`$ a positive integer, $`0<\epsilon<1`$. For $`F=\mu_U*\mu_V*1_L`$, some $`T\subset Z`$ satisfies

```math
 \log(2|Z|/|T|)\ll k^2\epsilon^{-2}\log(2+|L|/|V|)\log(2K),\qquad
 \|F(\cdot+t)-F\|_\infty\le\epsilon \quad(t\in kT-kT).
 \tag{A3}
```

Here $`kT`$ is the $`k`$-fold sumset.

Choose an even $`p\ge2`$ with $`p\asymp\log(2+|L|/|V|)`$ and $`(|L|/|V|)^{1/p}\le e`$. For independent uniform $`u_1,\ldots,u_s`$ in $`U`$ let $`f_{\mathbf u}(x)=s^{-1}\sum_j 1_L(x-u_j)`$, $`f=\mu_U*1_L`$. We have

```math
 \mathbb E_{\mathbf u}\|f_{\mathbf u}-f\|_p^p\le (C\sqrt{p/s})^p\beta_L.
```

Indeed Jensen allows replacing $`f`$ by an independent sample mean, then independently exchanging corresponding elements gives independent random signs on each summand of the difference. For coefficients $`b_j`$ the $`p`$-th moment of the signed sum is at most $`p^{p/2}(\sum b_j^2)^{p/2}`$ by pairing indices in the expansion. At each $`x`$, the $`b_j`$ are differences of indicators, so $`(\sum b_j^2)^{p/2}\le s^{p/2-1}\sum b_j^2`$, whose spatial average is at most $`2s^{p/2}\beta_L`$. Dividing by $`s^p`$ proves the estimate.

Take $`s=\lceil C' k^2\epsilon^{-2}p\rceil`$ large enough to give at least half the samples error at most $`\epsilon\beta_L^{1/p}/(2ke)`$. For each good sample and $`z\in Z`$, map the pair to $`(u_j+z)_j\in(U+Z)^s`$. Some image has at least $`|Z|/(2K^s)`$ preimages, all with distinct $`z`$. Take their $`z`$'s as $`T`$. Translates $`f(\cdot-z)`$ for $`z\in T`$ are within the preceding error of the same translated sample mean. Their differences give almost-periods in $`T-T`$, and adding $`k`$ of these multiplies the error by at most $`k`$. Convolve with $`\mu_V`$ and use Hölder with norm $`\|\mu_V\|_{p/(p-1)}=\beta_V^{-1/p}`$. This proves (A3).

## A4. A single density step and its initial moment

Put $`c=2^{-13}/100`$ and $`b=c/(4d)`$. Suppose $`A\subset B`$ has relative density $`\alpha>0`$, where $`B`$ is regular of rank $`d`$ and radius $`r`$. Fix $`\ell\ge3+\log(2/\alpha)`$. We show that at least one of the following occurs.

1. For regular $`H\prec_{c/d} B`$, $`J\prec_{c/(2d)} H`$, the number of ordered triples in $`A^3`$ satisfying $`x+z=2y`$ is at least $`\alpha^3 M^2\beta_H\beta_J/4`$.
2. There are a regular Bohr set $`B_*`$ of rank $`d_*`$ and radius $`r_*\le r`$, a translate and a number $`g\ge1+2^{-12}`$ such that the translate of $`A`$ has relative density at least $`g\alpha`$ in $`B_*`$, and

```math
 \log(r/r_*)\ll(\log g)\log(2d\ell/c),\quad
 \begin{cases}
 d_*\le d+O(\ell^3),\quad\text{or}\\
 d_*\le d+O(\ell^4)\ \text{and}\ g\ge \ell/2.
 \end{cases}
 \tag{A4}
```

In the second alternative the lower bound $`g\ge\ell/2`$ can be replaced by $`g\ge(1-2^{-12})^2(1-2^{-11})\ell`$, as proved below.

Choose $`H,J`$ as above. Write $`a=2^{-13}`$. The two functions $`\beta_B(\mu_A*\mu_H)`$ and $`\beta_B(\mu_A*\mu_J)`$ are supported on $`B_{1+c/d}`$ and have mean at least $`1-a`$ there. Each value is the relative density of $`A`$ on the corresponding translate divided by $`\alpha`$. A value at least $`1+2a`$ proves (A4) with no extra frequencies and $`r_*\ge b^2r`$. Otherwise choose a point where their sum is at least $`2-2a`$. Translating so this point is at the origin gives a common translate of $`A`$, denoted by $`A^+`$, of density at least $`(1-4a)\alpha`$ on each of $`H,J`$.

Set $`P=A^+\cap H`$, $`\lambda=|P|/|H|`$, $`\beta=\beta_H`$, $`U=2\cdot J`$, $`C=2\cdot(A^+\cap J)`$, $`\gamma=|C|/|U|`$. The regular set $`U`$ lies in $`H_{c/d}`$, by $`|1-\chi(2x)|\le2|1-\chi(x)|`$. If

```math
 \beta\mathbb E (\mu_P*\mu_P)\mu_C\ge1/2 ,
```

then counting the ordered endpoints in $`P`$ gives at least $`M^2\beta_H\beta_J\lambda^2\gamma/2`$ progressions, as required. Assume from now on this inequality fails.

We use a short form of [R, Lemmas 4.3, 4.4, A.7](https://arxiv.org/pdf/2603.27045v3). Set $`H_0=H_{1+c/d}`$, $`F=\mu_P-\mu_{H_0}`$, $`D=\beta\,\mu_P\circ\mu_P`$. On $`H_{c/d}`$ the two cross terms in each of $`F*F,F\circ F`$ both equal $`1/\beta_{H_0}`$ before subtraction, because $`H\pm x\subset H_0`$ and the Bohr sets are symmetric. The self-convolution of $`\mu_{H_0}`$ lies between $`\beta/\beta_{H_0}^2`$ and $`1/\beta_{H_0}`$ there. Consequently, putting $`q=\beta/\beta_{H_0}\ge1-a`$, we obtain on this domain

```math
 \beta F*F\le \beta\,\mu_P*\mu_P-q,\qquad
 D+(1-q)^2\le 1+\beta F\circ F\le D+1-q.
 \tag{A5}
```

Choose an even integer $`p\ge4`$ of order $`O(\ell)`$ such that $`\gamma^{-1/p}\le3/2`$, possible since $`\gamma\ge(1-4a)\alpha`$. Hölder on $`C\subset U`$ gives $`\|\beta F*F\|_{p(\mu_U)}\ge (1/2-a)2/3`$.

Choose $`V\prec_{c/d} U`$, $`W\prec_{c/d} V`$ and let $`\tau=(\mu_V\circ\mu_V)*(\mu_W\circ\mu_W)`$. Then $`\widehat\tau\ge0`$ and $`\tau`$ is supported in $`U_{4c/d}\subset U`$. Regularity of $`U`$ gives $`\mu_U\le 2\mu_{U_{1+4c/d}}*\tau`$ by inclusion of every $`x-\operatorname{supp}\tau`$ for $`x\in U`$ in $`U_{1+4c/d}`$. For every translate $`\tau_y=\tau(\cdot-y)`$,

```math
 \mathbb E (\beta F*F)^p\tau_y
 \le \mathbb E (\beta F\circ F)^p\tau .
```

Indeed, expand the product by Fourier inversion and take absolute values. Each squared Fourier coefficient of $`F`$ becomes its modulus squared, each phase from the translate disappears, and $`\widehat\tau`$ stays unchanged. Using evenness of $`p`$, averaging over $`y`$ and taking roots yields

```math
 \|\beta F\circ F\|_{p(\tau)}
 \ge 2^{-1/p}(1/2-a)2/3>1/4.
```

Each integer moment of $`\beta F\circ F`$ against $`\tau`$ is nonnegative by Fourier positivity, including odd moments. Keeping the term of degree $`p`$ in the expansion of the moment of $`1+\beta F\circ F`$ of order $`6p`$ gives

```math
 \|1+\beta F\circ F\|_{6p(\tau)}^{6p}\ge \binom{6p}{p}4^{-p}\ge (6/4)^p .
```

As $`(6/4)^{1/6}>1+2^{-4}`$, (A5) implies

```math
 \|D\|_{6p(\tau)}\ge 1+2^{-5}.
 \tag{A6}
```

## A5. Sifting and controlling self-energies

For nonempty $`X,Y`$ write $`e(X,Y)=\mathbb E_{x\in X,y\in Y} D(y-x)`$. We have $`0\le D\le 1/\lambda`$, and $`D`$ is even. The following is the weighted sifting of [R, Lemmas 4.6 and 4.7](https://arxiv.org/pdf/2603.27045v3).

For an integer $`m\ge1`$, put $`s=(\mathbb E_{X,Y}D(y-x)^m)^{1/m}`$. If $`s\ge1`$, there are $`X'\subset X,\ Y'\subset Y`$ with

```math
 \frac{|X'|}{|X|},\frac{|Y'|}{|Y|}\ge (\lambda s)^m/4,\qquad
 \mathbb P_{X',Y'}(D(y-x)\le(1-\epsilon)s)\le4(1-\epsilon)^m
 \tag{A7}
```

for a prescribed $`0<\epsilon<1`$. Indeed take $`m`$ independent uniform translates of $`P`$ and intersect their common part with $`X,Y`$, obtaining random relative sizes $`u,v`$. A pair $`x,y`$ survives with probability $`(\lambda^2\beta D(y-x))^m`$. Thus $`\mathbb E uv=(\lambda^2\beta s)^m`$, $`\mathbb E u=\mathbb E v=(\lambda\beta)^m`$. Weight the law of translates by $`uv/\mathbb E uv`$. Under this law the expected reciprocals of $`u,v`$ are at most $`(\lambda s)^{-m}`$, while the expected fraction of bad pairs is at most $`(1-\epsilon)^m`$. Markov's inequality and the union bound prove (A7).

The law $`\tau`$ is a mixture of difference laws from $`V`$ and $`W+t`$, obtained by choosing an independent second difference with opposite sign as $`t`$. By (A6) some translate gives $`s\ge1+2^{-5}`$ for $`m=\max(6p,1024)`$. Apply (A7) with $`\epsilon=2^{-7}`$ to obtain $`X\subset V`$, $`Y\subset W+t`$, both of relative density at least $`\lambda^m/4`$, with

```math
 \sigma=e(X,Y)\ge(1-2^{-7})^2(1+2^{-5})\ge1+2^{-7}.
```

We give a direct replacement for the localization in [R, Lemma 4.8](https://arxiv.org/pdf/2603.27045v3). If $`C_0`$ has relative density $`\eta`$ in a regular rank $`d`$ host $`H'`$, and $`H''\prec_{c/d}H'`$, define $`C_y=C_0\cap(y+H'')`$. Choose $`y`$ with probability proportional to $`|C_y|`$. Sampling uniformly from $`C_y`$ then has the uniform marginal on $`C_0`$, because each member occurs in exactly $`|H''|`$ slices. Hence $`\mathbb E_y e(C_0,C_y)=e(C_0,C_0)`$. There are at most $`2|H'|`$ possible $`y`$'s by regularity. Those slices with $`|C_y|<\lambda\eta|H''|`$ have total weight at most

```math
 2|H'|\lambda\eta|H''|/(|C_0||H''|)=2\lambda .
```

Their contribution is at most 2 since $`D\le1/\lambda`$. If $`e(C_0,C_0)>2`$, some remaining slice therefore satisfies

```math
 |C_y|\ge\lambda\eta |H''|,\qquad e(C_0,C_y)\ge e(C_0,C_0)-2 .
 \tag{A8}
```

Maintain $`X\subset H'`$, $`Y\subset H''+t`$, $`H''\prec_{c/d}H'`$, initially with hosts $`V,W`$. With $`\sigma=e(X,Y)`$, apply (A7) using $`m_0=10000,\epsilon=2^{-10}`$. By monotonicity the $`m_0`$-norm is at least $`\sigma`$, so the output $`X_1,X_2`$ has relative sizes at least $`\lambda^{m_0}/4`$ within $`X,Y`$, and

```math
 \mathbb P_{X_1,X_2}\big(D(y-x)\ge(1-2^{-10})\sigma\big)\ge 1-2^{-12}.
 \tag{A9}
```

If both $`e(X_i,X_i)\le2^8\sigma`$, stop. Otherwise use the offending $`X_i`$ for $`C_0`$ in (A8), translating it back to the origin of its host if needed. Replace $`X,Y`$ by $`C_0,C_y`$, with the corresponding larger and narrower hosts. The new $`\sigma`$ exceeds $`2\sigma`$, so there are at most $`\log_2\sigma_{\mathrm{final}}`$ replacements. Each replacement reduces the minimum guaranteed relative density by a factor at most $`4/\lambda^{m_0+1}`$ and reduces the larger radius by a factor at most $`2d/c`$. All hosts have the same rank and frequency set as $`U`$.

Use $`\sigma`$ for the terminal value, $`H',H''+t`$ for the final hosts, and $`\eta_i`$ for the relative densities of the final $`X_i`$ in them. Since $`1+2^{-7}\le\sigma\le1/\lambda`$ and $`\log(1/\lambda)=O(\ell)`$, we have

```math
 \log(2/\eta_i)\ll\ell^2,\quad e(X_i,X_i)\le 2^8\sigma,\quad
 r(H')\ge b^{3+\log_2\sigma}r,\quad r(H'')\ge b^{4+\log_2\sigma}r .
 \tag{A10}
```

Indeed $`r(V)\ge b^3r`$, only the second host can force a shrink of the larger radius at a replacement, and each logarithmic density loss is $`O(\ell)`$ after the initial $`O(\ell^2)`$ loss. The final pair satisfies (A9).

## A6. Charging the rank to the gain

Let $`S=\{z\in X_2-X_1:D(z)\ge(1-2^{-10})\sigma\}`$, so $`S`$ is nonempty by (A9). Let $`Z\prec_{c/d}H''`$, of radius at least $`b^{5+\log_2\sigma}r`$. Apply (A3) with $`U=-X_2,V=X_1,L=S`$, shift set $`Z`$, $`k=11,\epsilon=2^{-12}`$. Regularity yields

```math
 |-X_2+Z|\le2|H''|,\qquad |S|\le|H''+H'|\le2|H'|.
```

Thus $`K\le 2/\eta_2`$ is available and $`|S|/|X_1|\le2/\eta_1`$. In particular

```math
 \log(2|Z|/|T|)\ll\ell^4 .
 \tag{A11}
```

Here $`F(h)=\mathbb E_{X_1,X_2} 1_S(y-x+h)`$ has $`F(0)\ge1-2^{-12}`$, so $`F(h)\ge1-2^{-11}`$ for $`h\in kT-kT`$. If $`h`$ has density $`(\mu_T\circ\mu_T)^{*11}`$, independently of $`x,y`$, then

```math
 \mathbb E D(y-x+h)\ge(1-2^{-10})(1-2^{-11})\sigma\ge(1-2^{-9})\sigma .
 \tag{A12}
```

For $`\chi\in\widehat G`$ write $`u_\chi=\beta|\widehat{\mu_P}(\chi)|^2=\widehat D(\chi)`$, $`v_{i,\chi}=|\widehat{\mu_{X_i}}(\chi)|^2`$. The two terminal self-energies equal $`\sum u_\chi v_{i,\chi}\le2^8\sigma`$. Expanding (A12), taking absolute values and using $`2\sqrt{ab}\le a+b`$, for some $`i\in\{1,2\}`$ we have

```math
 \sum_{\chi} u_\chi v_{i,\chi}|\widehat{\mu_T}(\chi)|^{22}
 \ge(1-2^{-9})\sigma .
```

Fix this $`i`$. The contribution from the complement of $`\Delta=\{|\widehat{\mu_T}|\ge1/2\}`$ is at most $`2^{8-22}\sigma`$, so

```math
 E:=\sum_{\Delta} u_\chi\ \ge \sum_{\Delta}u_\chi v_{i,\chi}
 \ge(1-2^{-9}-2^{-13})\sigma .
 \tag{A13}
```

For any symmetric nonempty set $`B_*`$ on which all $`\chi\in\Omega`$ satisfy $`|1-\chi(z)|\le\nu=2^{-12}`$, the largest attainable relative density of a translate of $`P`$ on $`B_*`$ divided by $`\lambda`$ is at least

```math
 \beta\|\mu_P*\mu_{B_*}\|_2^2
 =\sum_{\chi}u_\chi|\widehat{\mu_{B_*}}(\chi)|^2
 \ge (1-\nu)^2\sum_{\Omega}u_\chi .
 \tag{A14}
```

In fact the density ratio is $`\beta\|\mu_P*\mu_{B_*}\|_\infty`$, and the convolved function is nonnegative with mean one.

If $`E\ge\ell`$, apply (A2) to $`T\subset Z`$ at $`\delta=1/2`$, producing $`B_*`$ of rank at most $`d+O(\ell^4)`$ and radius at least a constant times
$`r b^{5+\log_2\sigma}/(d^2\ell^4)`$ by (A11). Taking $`\Omega=\Delta`$ in (A14) and recalling $`P\subset A^+`$, we may use

```math
 g=(1-2^{-11})(1-\nu)^2 E
```

as a gain over $`\alpha`$. This is at least $`\ell/2`$, and by (A13) at least $`0.995\sigma`$.

If $`E<\ell`$, discard from $`\Delta`$ all $`\chi`$ with $`v_{i,\chi}<2^{-10}/\ell`$. The discarded weighted sum in (A13) is at most $`2^{-10}E/\ell<2^{-10}`$. The remaining $`\Omega`$ therefore satisfies

```math
 \sum_{\Omega}u_\chi\ge (1-2^{-9}-2^{-13}-2^{-10})\sigma .
```

Apply (A2) to $`X_i`$ in its own host, first removing the translation when $`i=2`$, at $`\delta=\sqrt{2^{-10}/\ell}`$. Translation preserves Fourier moduli, so $`B_*`$ satisfies (A14) for this $`\Omega`$. Its rank is at most $`d+O(\ell^3)`$ and its radius at least a constant times $`r b^{4+\log_2\sigma}/(d^2\ell^3)`$ by (A10). Hence we may use

```math
 g=(1-2^{-11})(1-\nu)^2(1-2^{-9}-2^{-13}-2^{-10})\sigma\ge0.995\sigma.
```

In both cases $`g\ge0.995(1+2^{-7})>1+2^{-12}`$, and $`1+\log\sigma\ll\log g`$. The indicated radius bounds imply (A4). This proves the density step.

## A7. Iteration

Embed an $`n`$-element interval in the odd cyclic group of order $`M=2n+1`$. Congruence of $`x+z`$ and $`2y`$ for members of the interval implies equality by the size of the difference. Let $`A_0`$ be a nonempty progression-free subset, $`\alpha_0=|A_0|/M`$, $`\ell=3+\log(2/\alpha_0)`$. Start with the whole group as the radius one rank one Bohr set using the trivial character. Apply A4–A6 repeatedly, replacing the set by a translate intersected with the next Bohr set whenever the count alternative does not hold. The current set stays inside a translate of $`A_0`$, so no nesting of successive frequency sets is required. The relative densities increase, so the same $`\ell`$ is admissible throughout.

The sum of $`\log g`$ through the process is at most $`\log(1/\alpha_0)<\ell`$. Thus at most $`O(\ell)`$ steps occur, and at most $`O(\ell/\log\ell)`$ steps have $`g\ge\ell/2`$, since $`\ell>3`$. The terminal rank $`d`$ and radius $`r`$ consequently obey

```math
 d\le 1+O(\ell^4)+O(\ell^5/\log\ell)=O(\ell^5/\log\ell),
 \qquad \log(1/r)=O(\ell\log\ell).
```

The intermediate rank bound is the same, which justifies summing the radius costs. In the terminating count alternative the only possible triples are diagonal, so

```math
 \alpha_0 M\ge \alpha_0^3 M^2\beta_H\beta_J/4 .
```

Both radii are at least $`b^2r`$, where $`b=c/(4d)`$. By A1,

```math
 \log M\le \log4+2\log(1/\alpha_0)+2d\log(8/(b^2r))=O(\ell^6).
```

This gives the result for all sufficiently large $`n`$ after absorbing absolute factors in the exponent. Decreasing the constant for the finitely many smaller $`n\ge3`$ is possible since the full interval contains $`1,2,3`$. This proves Theorem A.

## Sources and credits

The density increment and the repeated sifting with an energy stopping rule build on Rushil Raghavan, [*Improved Bounds for 3-Progressions*, version 3, Theorem 1.4 and Section 4](https://arxiv.org/abs/2603.27045v3), following Kelley–Meka and Bloom–Sisask. The treatment of almost-periods and local spectra follows Croot–Sisask, [Schoen–Sisask](https://arxiv.org/abs/1408.2568) and [Sanders](https://arxiv.org/abs/math/0605520).

Claude Opus 5.5 (Anthropic) developed this project's original argument for the energy split in Section A6 in November 2026. The present proof includes the translation argument using $`T-T`$ in A3 and a direct proof of the weighted localization in A5. The author credits GPT-6.3 Astra (OpenAI) and Claude Fable 5.2 (Anthropic) as AI research assistants. The arguments have received model-assisted checks. Expert review remains open.
