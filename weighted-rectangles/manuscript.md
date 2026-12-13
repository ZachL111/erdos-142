# Quantitative extraction from large additive energy via weighted rectangles

**Zachary J. Lewis** · Independent researcher · December 2026

[zachthinksmedia@gmail.com](mailto:zachthinksmedia@gmail.com)

All groups below are abelian, with no restriction on torsion. All sets and random variables have finite support. Logarithms are natural. No priority claim is made.

## 1. Result

**Theorem 1.** Let B be a nonempty finite set, $`m=|B|`$, and suppose that

```math
 E(B)=\#\{(x,y,z,w)\in B^4:x+y=z+w\}\ge m^3/K,\qquad K\ge 1 .
```

For each $`0<\epsilon<1/2`$ there is $`D\subseteq B`$ with

```math
     |D|\ge(1-\epsilon)m/\sqrt K,\qquad
            |D-D|\ll_\epsilon K^{32/9}|D| .                           \tag{1.1}
```

There is also a possibly different subset $`D\subseteq B`$ with

```math
     |D|\gg m K^{-23/25},\qquad |D+D|\ll K^{88/25}|D|.                \tag{1.2}
```

All constants except the one marked by $`\epsilon`$ are absolute.

Theorem 1.2 of Christian Reiher and Tomasz Schoen, [Note on the Theorem of Balog, Szemerédi, and Gowers](https://link.springer.com/article/10.1007/s00493-024-00092-5), Combinatorica 44 (2024), 691–698, hereafter [RS], has exponent 4 in (1.1). We use their large and intermediate multiplicity arguments [RS, Lemmas 2.1, 2.2 and §3] with an additional lower cutoff. For small multiplicities we use a weighted bipartite rectangle. It allows us to keep all multiplicity scales simultaneously. The proof of the sum bound uses a cutoff on both sums and differences.

For a law $`(p_z)`$ write $`H=-\sum_z p_z\log p_z`$ with $`0\log0=0`$. Conditional entropy is averaged over the label, and $`I(U;V)=H(U)-H(U\mid V)`$. We use the chain rule, reduction of entropy under conditioning, and entropy submodularity in the form

```math
 H(R)+H(S)\ge H(R,S)+H(T)
```

whenever T is a function of R and also of S. The latter follows by conditioning on T and using subadditivity. We also use $`H(R)\le-\mathbf E\log \pi(R)`$ for any probability law $`\pi`$ positive on the support of R, by Jensen's inequality.

## 2. A coupling with prescribed marginals

Fix $`0<m_0\le m`$ real and $`\sigma\in\{-1,+1\}`$. Set

```math
 g=\min_{D\subseteq B,\ |D|\ge m_0}
              \log\frac{|D+\sigma D|}{|D|} .
```

Then $`g\ge0`$. For every probability law $`\lambda`$ on B we can couple two draws $`U,U'`$ with these marginals so that

```math
 H(U+\sigma U')\ge H(U)+g(1-8m_0\|\lambda\|_\infty)-O(1).             \tag{2.1}
```

We give details to keep the error absolute even when the atom sizes vary by an arbitrarily large factor.

Partition the positive atoms into bins $`2^{-j-1}<\lambda(x)\le 2^{-j}`$, with $`j=0,1,\ldots`$. Work separately in each nonempty bin, keeping its original mass. Each vertex initially has demand $`\lambda(x)`$. At stage $`i=0,1,\ldots`$, let b be the total remaining demand in that bin. If $`b2^j/2\ge m_0`$, fill a symmetric nonnegative matrix of mass $`b/2`$, with row sums at most the current demands and with mass at most $`2^{-j}e^{-g}`$ on each signed output.

For existence maximize the mass up to $`b/2`$ with these constraints, using compactness. If the maximum is smaller there are more than $`b2^j/2`$ vertices with positive unfilled demand. Every signed output from two such vertices must be saturated. Otherwise one could make a positive symmetric increment, or one diagonal increment. In the difference case the loads on opposite outputs coincide by symmetry, and if the two outputs are equal we can simply use a sufficiently small increment. These vertices have at least $`e^g b2^j/2`$ outputs, so saturation requires at least $`b/2`$ total mass, a contradiction.

Subtract the row sums and proceed. When the condition fails, finish with the product of the remaining demands divided by b, labeling this last stage by $`*`$ in every bin. This last matrix gives mass at most $`2^{-j}`$ to any output, since for each first input the second is fixed by the output. Its mass is $`<2m_0 2^{-j}`$. In a nonempty bin $`2^{-j}<2\|\lambda\|_\infty`$, so the last stages together have mass at most $`8m_0\|\lambda\|_\infty`$ by geometric summation. Adding all the matrices gives a symmetric coupling with the required marginals.

Let $`L`$ be the stage label, $`T=U+\sigma U'`$. Then $`H(L)=O(1)`$ since the total at each ordinary stage i is at most $`2^{-i-1}`$, and the last label is a single atom. For each fixed stage and output let $`a_j`$ denote its mass in bin j, $`a=\sum_j a_j`$, and $`b_j=2^{-j}e^{-g_i}`$, where $`g_i=g`$ at ordinary stages and $`g_*=0`$.

For $`a>0`$ we have $`a_j\le b_j`$, and

```math
 \sum_j a_j\log(a/b_j)\le\sum_{j:b_j<a} b_j\log(a/b_j)\ll a
```

because the $`b_j`$ are geometric with ratio $`1/2`$. Indeed the first term on the right has $`b_j/a\in[1/2,1)`$ unless the sequence already starts below $`a/2`$, and in either case the bound follows by summing the geometric series and its first moment. Summing over stages and outputs now gives

```math
 H(T,L)\ge \mathbf E[j\log 2+g_L]-O(1)
           \ge H(U)+g(1-8m_0\|\lambda\|_\infty)-O(1),
```

where j is the bin of U. Here the second step uses $`-\log\lambda(U)<(j+1)\log 2`$. Subtracting $`H(L)`$ proves (2.1).

## 3. Weighted rectangles

We may and do decrease K to $`m^3/E(B)`$, which only strengthens the conclusions. Put

```math
 \ell=\log m,\quad u=\log K,\quad
 r_\tau(z)=\#\{(x,y)\in B^2:x+\tau y=z\},\quad \tau=\pm1 .
```

For either sign, $`\sum_z r_\tau(z)=m^2,\ \sum_z r_\tau(z)^2=m^3/K`$. Fix $`0<\eta<1`$, $`0<\theta<1/4`$. Suppose for one sign

```math
    \sum_{z:\,r_\tau(z)<mK^{-1+\theta}} r_\tau(z)^2\ge\eta m^3/K .
                                                                    \tag{3.1}
```

For $`x\in B,\ y\in\tau B`$, let

```math
 w(x,y)=\frac{K}{m}r_\tau(x+y)\,1_{\{r_\tau(x+y)<mK^{-1+\theta}\}} .
```

Thus $`0\le w\le K^\theta`$ and the mean on $`B\times\tau B`$ is at least $`\eta`$. The weight is invariant under $`(x,y)\mapsto(\tau y,\tau x)`$, using $`r_-(z)=r_-(-z)`$.

Draw $`{\bf X}=(X_1,X_2)`$ in $`B^2`$ and $`{\bf Y}=(Y_1,Y_2)`$ in $`(\tau B)^2`$ with probability proportional to $`\prod_{i,j=1}^2w(X_i,Y_j)`$, allowing repetitions. Writing

```math
 L(y_1,y_2)=\sum_{x\in B}w(x,y_1)w(x,y_2),\qquad
 \mathcal Z=\sum_{y_1,y_2\in\tau B}L(y_1,y_2)^2 ,
```

the normalizing constant is $`\mathcal Z\ge m^4\eta^4`$. Indeed the sum of all L's is the sum over x of the squared row totals, so we can apply Cauchy twice.

Each side is conditionally iid given the other, and the law is invariant under exchanging sides and multiplying all coordinates by $`\tau`$, and under exchanging the two positions on either side. Given $`{\bf Y}`$, let $`\lambda`$ be the conditional law of $`X_1`$. Then

```math
 \mathbf E\|\lambda\|_\infty
 \le K^{2\theta}\frac{\sum L}{\sum L^2}
 \le \frac{K^{2\theta}}{m\eta^2}.
```

Define

```math
 v=\mathbf E\log w(X_1,Y_1)\le\theta u,\qquad
 p=\ell+u-2v,\qquad x=H(X_1\mid{\bf Y})=\ell-d,\quad M=H(X_1)=\ell-e,\quad
 r=I(X_1;X_2).
```

We have

```math
 H(X_i+Y_j)\le p,\qquad
 2d+2e+r\le4v+4\log(1/\eta).                                        \tag{3.2}
```

The first bound follows by comparing the output law to
$`\pi(z)=K r_\tau(z)^2/m^3`$, since
$`-\mathbf E\log\pi(X_i+Y_j)=p`$.
For the second, compute the full entropy in two ways,

```math
 H({\bf X},{\bf Y})=\log\mathcal Z-4v=2M-r+2x .
```

For either desired sign $`\sigma`$ apply §2 conditionally on $`{\bf Y}`$, with

```math
               m_0=\frac{\eta^2 m K^{-2\theta}}{32(1+u)} .
```

We obtain conditionally coupled $`U,U'`$ of marginal law $`\lambda`$ with

```math
 H(U+\sigma U'\mid{\bf Y})\ge x+G,\qquad
 G=\left(1-\frac{1}{4(1+u)}\right)g-C_0                             \tag{3.3}
```

for an absolute $`C_0`$. It remains to bound G.

## 4. Entropy of the four edge sums

Put

```math
 \begin{gathered}
 Z=X_1+X_2,\quad W=Y_1+Y_2,\quad A=H(Z\mid{\bf Y}),
 \quad F=H(X_1-X_2\mid{\bf Y}),\\
 q=I(Z;{\bf Y}),\quad h=H(Z+Y_1)=H(W+X_1),\qquad c=H(Z+W).
 \end{gathered}
```

In particular $`H(W)=H(Z)=A+q`$. First

```math
 h\le2p-x+r,\qquad q\le2(h-A)+r.                                  \tag{4.1}
```

Indeed $`(X_1,Y_1+X_2)`$ and $`(X_2,Y_1+X_1)`$ each reveal $`Z+Y_1`$, and together reveal $`({\bf X},Y_1)`$. By submodularity

```math
     h+2M-r+x\le2(M+p).
```

Similarly $`(Z,Y_1)`$ and $`(Z,Y_2)`$ give

```math
       (A+q)+(2M-r+A)\le 2H(Z,Y_1)\le2(M+h).
```

We next prove

```math
 c\le4p-2x-F,\qquad 2c\le8p-4x-\tfrac32F-\tfrac12A+\tfrac12r .     \tag{4.2}
```

Write T for the joint entropy of the four edge sums $`X_i+Y_j`$. Each of the two diagonals reveals $`Z+W`$, giving $`c+T\le4p`$. A row $`(X_2+Y_1,X_2+Y_2)`$ reveals $`Y_1-Y_2`$, and given $`{\bf Y}`$ still has entropy x. By symmetry $`H(Y_1-Y_2)\ge F`$. The remaining row contributes at least x, by conditioning on $`X_2,{\bf Y}`$, whence $`T\ge F+2x`$. This proves the first inequality.

For a second lower bound on T set

```math
 f=H(X_1,X_2+Y_1,X_2+Y_2).
```

The same row computation gives $`T\ge f-M+x`$. The tuple defining f and the tuple with $`X_1,X_2`$ interchanged each determine $`(Z+Y_1,Z+Y_2)`$, and together recover the full rectangle. Hence

```math
  2f\ge2M-r+2x+H(Z+Y_1,Z+Y_2)\ge 2M-r+2x+F+A ,
```

since the last pair reveals $`Y_1-Y_2`$ and given $`{\bf Y}`$ has entropy A. Thus
$`T\ge2x+(F+A-r)/2`$. Adding this to $`T\ge F+2x`$ proves the remaining bound of (4.2).

## 5. Testing the coupling

Add $`X_3,X_4`$ as further iid conditional draws from $`\lambda`$, independent of the previous two given $`{\bf Y}`$. Write

```math
       J=H(Z-X_3\mid{\bf Y}),\qquad B_4=H(Z-X_3-X_4\mid{\bf Y}) .
```

We claim that

```math
       J\le c+h-A+M-x,\qquad B_4\le2c-A+q.                          \tag{5.1}
```

Indeed for $`R=X_3`$ or $`R=X_3+X_4`$, the outputs $`Z+W,R+W`$ determine $`Z-R`$ and still reveal W given $`Z,R`$. Further,

```math
 \begin{aligned}
 H(Z+W)+H(R+W)&\ge H(Z-R\mid{\bf Y})+H(W\mid Z,R),\\
 I(W;Z,R)&\le I({\bf Y};Z,R)
 \le q+I({\bf Y};R).
 \end{aligned}
```

The last inequality uses conditional independence. Substituting $`H(W)=A+q`$ and $`I({\bf Y};R)=M-x`$ or q gives (5.1).

Take auxiliary noise V independent of $`U,U'`$ given $`{\bf Y}`$. The two outputs $`U+V,U'-\sigma V`$ determine $`U+\sigma U'`$ and given both U inputs still determine V. Thus

```math
 H(U+V\mid{\bf Y})+H(U'-\sigma V\mid{\bf Y})\ge x+G+H(V\mid{\bf Y}).
                                                                    \tag{5.2}
```

Always use fresh conditional draws independent of the coupled pair when constructing V. Taking V to be a difference of two such draws gives

```math
                            2J\ge x+G+F
```

for either sign, since the noise is conditionally symmetric.

### Differences

For $`\sigma=-1`$, take V to be one draw or its negative in (5.2). This gives $`A,F\ge x+G/2`$, and therefore $`J\ge x+3G/4`$. Next take V to have the conditional law of $`X_3-Z`$, of conditional entropy J. This yields $`2B_4\ge x+G+J`$, whence $`B_4\ge x+7G/8`$. By (5.1) and (4.2),

```math
 x+\tfrac78G\le 2c-A+q \le 8p-4x-2F-A+q,
 \qquad \tfrac{19}{8}G\le8(p-x)+q .
```

By (4.1), $`q\le4(p-x)+3r-G`$. Thus by (3.2)

```math
 \tfrac{27}{8}G\le12(p-x)+3r
     =12u-24v+12d+3r\le12u+O_\eta(1).
```

By (3.3) the subset minimizing the ratio for this sign satisfies

```math
         |D|\ge m_0,\qquad |D-D|/|D|\ll_\eta K^{32/9}.               \tag{5.3}
```

Indeed dividing by $`1-1/(4(1+u))`$ costs only a bounded additive amount on a bound of order $`1+u`$.

### Sums

For $`\sigma=+1`$, take V to be one fresh draw in (5.2). Then $`A+F\ge2x+G`$. Therefore by (5.1), (4.1) and (4.2)

```math
 \begin{aligned}
 3x+2G&\le 2J+A\\
      &\le 2c+2h-A+2(M-x)\\
      &\le 12p-6x-\tfrac32(A+F)+\tfrac52r+2(M-x).
 \end{aligned}
```

Use $`A+F\ge2x+G`$ again and (3.2) to conclude

```math
 7G\le24(p-x)+5r+4(M-x)
     =24u-48v+28d+5r-4e\le24u+8v+O_\eta(1).
```

As $`v\le\theta u`$, (3.3) yields a subset with

```math
             |D|\ge m_0,\qquad |D+D|/|D|\ll_\eta K^{(24+8\theta)/7}.
                                                                    \tag{5.4}
```

## 6. The sum conclusion

Take $`\theta=2/25,\ l=mK^{-1+\theta}`$. If (3.1) holds for either sign with $`\eta=1/100`$, use (5.4). We have

```math
 (24+8\theta)/7=88/25,\qquad
 m_0\gg mK^{-2\theta}/(1+\log K)\gg l .
```

Here the last estimate follows since $`3\theta<1`$.

Otherwise use the reflection argument, a version of [RS, Lemma 3.1] with two cutoffs.

Sum slices $`P_t=B\cap(t-B)`$ of size at least l contribute more than $`99m^3/(100K)`$ to the sum of squared sizes. Call a pair $`x,y`$ bad if $`r_-(x-y)<l`$. The number of bad ordered pairs across all sum slices is
$`\sum_{r_-(z)<l}r_-(z)^2<m^3/(100K)`$,
since a pair belongs to exactly $`r_-(x-y)`$ slices. Some slice P of size at least l therefore has at most $`|P|^2/99`$ bad pairs.

Remove all vertices having more than $`|P|/4`$ bad partners in P. This preserves the reflection $`x\mapsto t-x`$ and leaves $`D`$ of size $`\gg|P|`$. Each pair in D has at least $`|P|/2`$ common good partners in P. Thus every element of $`D-D`$ has at least $`|P|/2`$ representations as a difference of members of
$`Q=\{z:r_-(z)\ge l\}`$,
by subtracting a common good partner from the two endpoints. By the energy identity $`|Q|\le m^3/(Kl^2)=mK^{1-2\theta}`$. Consequently

```math
             |D+D|/|D|=|D-D|/|D|
                     \ll (|Q|/l)^2\le K^{4-6\theta}=K^{88/25}.
```

This proves (1.2).

## 7. The difference conclusion

Fix $`\epsilon`$ as in Theorem 1. Take $`\eta=\epsilon/8,\ \theta=2/9`$. If (3.1) holds for differences, (5.3) proves (1.1) for sufficiently large K in terms of $`\epsilon`$, since
$`m_0/(mK^{-1/2})\gg_\epsilon K^{1/18}/(1+\log K)\to\infty`$. For bounded K we include all positive small counts in the intermediate range below.

If the differences of multiplicity at least $`m/\sqrt K`$ contribute at least $`\eta m^3/K`$, use the method of [RS, Lemma 3.1]. As in §6 but for slices $`B\cap(B+t)`$, declare a pair bad if
$`r_-(x-y)<\xi m/K,\ \xi=\eta\epsilon/8`$.
The number of bad pairs summed over slices is at most $`\xi m^3/K`$, since each pair occurs in exactly $`r_-(x-y)`$ slices. Some large slice P has bad fraction at most $`\epsilon/8`$. After the same pruning as in §6 the size is at least $`(1-\epsilon)|P|`$, and the pool of good differences has size at most $`mK/\xi`$. This gives the stronger estimate $`|D-D|/|D|\ll_\epsilon K^3`$.

In all remaining cases the differences with

```math
               mK^{-1+\theta}\le r_-(t)<m/\sqrt K
```

carry at least $`(1-\epsilon/4)m^3/K`$ of energy, with the lower bound on $`r_-(t)`$ replaced by strict positivity for bounded K. In the bounded case reset $`\theta=0`$ for the estimates that follow. We give the remaining details of the argument from [RS, Lemmas 2.1–2.2 and §3] in order to keep track of the saving in S provided by the lower cutoff.

Index these remaining differences in decreasing order of their counts and put

```math
 x_i=r_-(t_i)\sqrt K/m,\quad S=\sum x_i,\quad T=\sum x_i^2 .
```

Then $`0<x_i\le1,\ T\ge(1-\epsilon/4)m,\ S\le m K^{1/2-\theta}`$ where $`\theta=2/9`$ (or 0 for bounded K). Indeed the sum of the selected counts is at most $`E(B)/(mK^{-1+\theta})`$ when the lower cutoff is in force.

Here is the prefix selection of Reiher and Schoen in the needed form. For $`\alpha=1-\epsilon/4`$, there is a prefix I with

```math
 W=\sum_{i\in I}x_i\ \ge\alpha T,\qquad
               |I|^4\ll_\epsilon W^6 S^2/T^4 .
```

Let j be the first index at which the partial sum reaches $`\alpha T`$ and L the last with $`x_L\ge(1-\alpha)T/(2S)`$. Before j the sum of squares is less than $`\alpha T`$, and after L it is at most $`(1-\alpha)T/2`$. Hence $`j\le L`$ and this interval carries at least $`(1-\alpha)T/2`$ in squares. We have $`L\le 4S^2/((1-\alpha)^2 T)`$. If for every i in this interval

```math
 i x_i \ \le\sum_{h\le i}x_h < c_\epsilon i^{2/3}T^{2/3}S^{-1/3},
```

the interval contributes at most $`3c_\epsilon^2T^{4/3}S^{-2/3}L^{1/3}`$, impossible for sufficiently small $`c_\epsilon`$. The desired prefix follows.

Use the bipartite graph on two copies of B with left minus right in the prefix value set $`\{t_i:i\in I\}`$. Its edge density is

```math
       \delta=W/(m\sqrt K)\ge(1-\epsilon/2)/\sqrt K .
```

We recall the common neighbor argument. Put $`\xi=\epsilon/2`$, call a left pair bad when it has fewer than $`\xi^2\delta^2 m/8`$ common right neighbors and let $`b(N)`$ count bad ordered pairs in N. Summing over all right neighborhoods N (subsets on the left), $`\sum |N|^2\ge \delta^2 m^3`$ and $`\sum b(N)\le\xi^2\delta^2m^3/8`$. Thus some such N has

```math
                |N|^2-(8/\xi)b(N)\ge (1-\xi)\delta^2m^2 .
```

Remove from N all vertices having more than $`|N|/4`$ bad partners in N, getting
$`  |D|\ge(1-\xi/2)|N|\ge(1-\xi)\delta m `$
since $`1-\xi/2\ge\sqrt{1-\xi}`$. For each pair in D we obtain at least
$`(|N|/2)(\xi^2\delta^2m/8)^2`$ walks of length four, using each common good partner as the middle vertex. With the first vertex fixed, the four edge differences determine the walk, and their alternating sum gives the endpoint difference. Taking one pair per difference yields

```math
 \frac{|D-D|}{|D|}\ll_\epsilon
 \frac{|I|^4}{\delta^6m^4}\ll_\epsilon
 \frac{m^2K^3 S^2}{T^4}\ll_\epsilon K^{4-2\theta}.
```

This is (1.1), as $`4-4/9=32/9`$ and in the bounded case $`K^{4/9}`$ is absorbed into the constant. $`\square`$

## Acknowledgments and status

The author credits GPT-6.3 Astra (OpenAI) and Claude Fable 5.2 (Anthropic) as AI research assistants. The arguments have received model-assisted checks. Expert review remains open. The [Lean supplement](README.md#verification) checks selected algebraic implications from the inequalities in the proof.
