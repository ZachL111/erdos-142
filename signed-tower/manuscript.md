# Signed displacements in a torus construction for three-term progression-free sets

**Zachary J. Lewis**<br>
Independent researcher<br>
13 December 2026

## Abstract

A recursive construction on the torus gives a lower bound for the largest three-term progression-free subset of an integer interval. A signed displacement distinguishes the two ways of passing to the next dimension. Keeping the displacement separate from the real state that controls arithmetic progressions allows the two branches to use the same interval of normalized states. An exact rational certificate gives a volume rate of at least $0.580517$ per coordinate. The resulting coefficient in the integer bound, with natural logarithms, is strictly below $2.08583067$.

## 1. Result and background

Let $r_3(N)$ be the maximum size of a subset of $\{1,\ldots,N\}$ containing no three distinct integers in arithmetic progression. Write $\log$ for the natural logarithm.

**Theorem 1.** Put $\lambda=580517/10^6$. For every fixed

$$
C>\sqrt{8\log(1/\lambda)}
$$

and all sufficiently large $N$,

$$
r_3(N)\ \ge\ N\exp\left(-C\sqrt{\log N}\right).
$$

In particular one may take $C=2.085831$.

This theorem improves the coefficient in the lower bounds discussed below. It leaves open the asymptotic formula requested in [Erdős problem 142](https://www.erdosproblems.com/142). The proof is computer-assisted. The only numerical input is an explicit array of integers, used in Section 5 to certify an inequality between functions.

### Earlier constructions

[Behrend](https://doi.org/10.1073/pnas.32.12.331) used the strict convexity of a squared norm to find a large progression-free set on a sphere. [Elsholtz, Hunter, Proske and Sauermann](https://arxiv.org/abs/2406.12290v1) improved the leading coefficient using two-dimensional blocks. [Elsholtz and Roth](https://arxiv.org/abs/2611.40206v1), Theorems 1.1 and 1.2, built a tower of sets on tori and established an integer bound from their potentials. Their Theorem 1.2 gives a coefficient below $2.60685$ in the convention $N\,2^{-(C_2+o(1))\sqrt{\log_2 N}}$. The corresponding coefficient here is $C_2\sqrt{\log 2}$.

The starting point for the present geometry is the work of Deldor14. The [moving window](https://github.com/Deldor14/open-math-agents/blob/8387ad6134916ccf25ae3387a72315b3cd721883/research/erdos142-geometry-dossiers/clipped-state/README.md) and [two-state construction](https://github.com/Deldor14/open-math-agents/blob/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window/README.md) supply the clipped angular interval, the two tail maps, the terminal interval, the triple-sum test and the use of a decreasing sequence of weights in the height. Deldor14's [displacement calculation](https://github.com/Deldor14/open-math-agents/blob/901dc30a656092214809e79071587d9303dc5f4b/research/erdos142-geometry-dossiers/two-state-window/Displacement.md) reports a volume rate of at least $0.580509532383$.

[Danil Pokulevskii](https://github.com/555tery/quandle-orbit-series/tree/091d255a21a654eb91e83e3b72af43c7ea3cafca/behrend-constant-2505367) refined this displacement. For that specific tower, [Alexander Stephen Donahue](https://github.com/0thernes/erdos-142-atlas/blob/58561c07aa30982ed1fe9545a3eb8e961358403e/lab/tower_envelope/Envelope.tex) reports a two-sided enclosure

$$
0.58050965794\ \le\ \sup_{d\ge1} V_d(0)^{1/d}\ \le\ 0.58050965873
$$

for the volumes in his notation. These numerical comparisons concern the cited constructions. The upper endpoint is specific to that operator. None of the reported numerical bounds enters the proof here.

### How the displacement works

Each step reads one angle and applies one of two maps to the remaining coordinates. A possible carry of $-1$ in a midpoint equation changes the problem into a sum of three points with target the vector of halves. Two direct branches and one reflected branch enter this test with coefficients $1,1,-2$.

We use those same integers for a displacement of the real state, and compensate with a second displacement of the angular interval. The three shifts cancel when the test is created. In all subsequent steps of that test only direct branches can occur. There a one-sided inequality suffices, even if the three states cross the activation threshold at different steps. This allows the active branches to have identical normalized ranges and leads to a volume operator with two rows.

## 2. The torus sets

Write $\mathbb T=\mathbb R/\mathbb Z$ and give each torus its uniform probability measure. Let $\tau$ denote the vector of halves in the dimension at hand. Fix

$$
\begin{gathered}
I=[-3/8,5/8],\qquad w=271/400,\qquad g=-1/6,\\
r=27/1000,\qquad t=7/1000,\qquad \ell=-gt/(2w),\\
a_0=1,\qquad a_1=1-r,\qquad n=32000.
\end{gathered}
$$

In particular $0<\ell<1/100$ and

$$
rw/3+\ell<t. \tag{1}
$$

The incoming state consists of $z\in I$ and a flag $\sigma\in\{0,1,-2\}$. The initial values are $z=\sigma=0$. Define

$$
i=\mathbf 1_{\sigma\ne0},\qquad s=a_i z,\qquad U=z+\sigma t.
$$

The variable $U$ tracks real midpoint relations. The variable $s$ controls the upper end of the angular interval. For $i=0,1$, let $q_i$ be the first grid point $-3/8+j/n$ satisfying

$$
a_i q_i\ \ge\ \frac14+\frac{t-gq_i}{2w}.
$$

The slope $a_i+g/(2w)$ is positive. The two grid indices are $21311$ and $21607$, respectively, so $0<q_i<3/8$.

Define the set $S_d(z,\sigma)\subseteq\mathbb T^d$ recursively. At depth $d=1$ use the interval $(1/6,1/2)$ at every state. For $d\ge2$ represent the first angle by $Y\in[-1/10,9/10)$ and write $x\in\mathbb T^{d-1}$ for the tail. Put $y=Y-\sigma\ell$.

Call the state active if $z>q_i$, and put $\epsilon=1$ in that case and $\epsilon=0$ otherwise. Set

$$
p=\begin{cases}
(t-gz)/(2w), & \epsilon=1,\\
\max(0,\min(s-1/4,-gz/(2w))), & \epsilon=0.
\end{cases}
$$

The first test is

$$
p<y<\min(3/4+p,1/2+s),\qquad y\ne1/2+p. \tag{2}
$$

The point belongs to $S_d(z,\sigma)$ exactly when it passes (2) and its child $x'$ belongs to $S_{d-1}(z',\sigma')$. The rules are

$$
\begin{array}{c|c|c|c}
 &x'&U'&\sigma'\\ \hline
 y<1/2+p &x & 2w(Y-1/6)+gU &\epsilon\\
 y>1/2+p & \tau-2x &-2\big(2w(Y-2/3)+gU\big)&-2\epsilon
\end{array}
\qquad z'=U'-\sigma't. \tag{3}
$$

Call the first branch direct and the second reflected. The operations on the tail are taken modulo one, while $U'$ and $z'$ are real. The displacement identity

$$
                       2wY+gU=2wy+gz                                      \tag{4}
$$

follows from $2w\ell+gt=0$.

### Ranges of the states

We have $0\le p<1/10$, since $p\le (t-g\cdot5/8)/(2w)<1/10$. Thus the window for $Y$ lies strictly inside the representative interval, between $-2\ell$ and $3/4+1/10+\ell$. Whenever $p>0$, the cutoff condition in the active case and the minimum defining $p$ in the inactive case give $s\ge1/4+p$.
Consequently the two branch lengths in (2) are

$$
              1/2+\min(0,s),\qquad \max(0,\min(1/4,s)).
$$

At an inactive state set

$$
\begin{aligned}
 A&=gz+2wp-w/3, & B&=A+w+2w\min(0,s),\\
 E&=-2A,         & D&=E-4w\max(0,\min(1/4,s)).
\end{aligned}                                                            \tag{5}
$$

By (3) and (4), the direct branch traverses $(A,B)$ in increasing order and the reflected branch traverses $(D,E)$ in decreasing order. An empty branch has zero length. Here $-3/8\le z\le3/8$ and $gz+2wp$ lies between $gz$ and $0$. In particular $|gz+2wp|\le1/16$, so all four endpoints are in

$$
            [-w/3-1/8,\,2w/3+1/8]\ \subset I .
$$

At an active state we have $gz+2wp=t$, and the respective lengths are $1/2$ and $1/4$. At the lower end $y=p$ the direct expression for $U'$ is $t-w/3$. At the dividing point $y=1/2+p$ the reflected expression for $U'$ is $-2t+2w/3$. Subtracting the signed displacement $\sigma't$ makes both branches traverse the same interval

$$
                         -w/3<z'<2w/3,                                   \tag{6}
$$

in opposite directions. This verifies that the recursion stays inside its state space.

## 3. Excluding a triple sum

**Lemma 2.** Take three states $(z_j,\sigma_j)$ at the same depth and use subscripts for their associated variables. Suppose that

$$
             \sum_j U_j=0,\qquad
             \sum_j\sigma_j\ell\ge0,\qquad
             \sum_j(s_j+\sigma_j\ell)\le0.                               \tag{7}
$$

Three points in the corresponding sets cannot add to $\tau$ on the torus.

**Proof.** At depth one the three representatives have real sum strictly between $1/2$ and $3/2$, proving the assertion. At greater depth, (2) and (7) give $0<\sum_j Y_j<3/2$. For a sum equal to $\tau$, the real sum must therefore be $1/2$. This gives

$$
          \sum_j y_j=1/2-\sum_j\sigma_j\ell\le1/2.
$$

Since each $y_j>0$, all three branches are direct. Their child states satisfy

$$
           \sum_j U'_j=2w\left(\sum_j Y_j-1/2\right)+g\sum_j U_j=0 .
$$

Each outgoing flag is $0$ or $1$. For flag $0$ we have $s'+\sigma'\ell=U'$. For flag $1$, (1) and (6) give

$$
         s'+\sigma'\ell-U'=-rz'+\ell-t\le rw/3+\ell-t<0.
$$

Thus (7) holds for the children even if some parents are active and others inactive. All tails pass unchanged and would again have to sum to $\tau$. Induction proves the lemma. $\square$

**Corollary 3.** At depth at least two, consider a torus progression with points in three corresponding sets, with the second point the midpoint. Suppose the states are all active or all inactive, and $U_1+U_3=2U_2$. It is impossible to have both

$$
 Y_1+Y_3-2Y_2=-1
 \quad\text{and the branch order direct, reflected, direct.}             \tag{8}
$$

**Proof.** By (3) the sum of the child real states is

$$
       2w(Y_1+Y_3-2Y_2+1)+g(U_1+U_3-2U_2)=0 .
$$

The child flags in order are either $(0,0,0)$ or $(1,-2,1)$. They sum to zero. Hence $\sum_j z'_j=0$, and since the three children have the same index $i'$, also $\sum_j s'_j=0$. All three conditions in (7) hold. But the original tails obey $x_1+x_3=2x_2$ on the torus, so the three children $x_1,\tau-2x_2,x_3$ sum to $\tau$, contradicting Lemma 2. $\square$

## 4. A height detecting endpoint differences

Write $S_d=S_d(0,0)$, and for a torus coordinate $u$ let $\|u\|_{\mathbb T}$ denote the distance to the nearest integer.

**Lemma 4.** Fix $d$ and set $K=2^d$. There exist compact subsets $S\subseteq S_d$ with measure arbitrarily close to that of $S_d$, equipped with a bounded measurable function $F$ and a constant $c>0$, such that for all $X_1,X_2,X_3\in S$ with $X_1+X_3=2X_2$ in $\mathbb T^d$,

$$
 F(X_1)+F(X_3)-2F(X_2)
     \ \ge\ c\sum_{j=1}^d\|K(X_{1,j}-X_{3,j})\|_{\mathbb T}^2.            \tag{9}
$$

Here $X_{i,j}$ denotes the original $j$th torus coordinate. The constant may depend on the compact subset.

**Proof.** Retain a margin of at least $\delta>0$ from the ends of every window, the dividing point in (2) and the activation cut $z=q_i$ at each nonterminal step. Include the terminal interval's two endpoints in the margin tests. On any fixed branch path each new angular coordinate is obtained from the corresponding original coordinate by multiplying by a nonzero signed power of two and adding a constant, modulo one. Thus, conditional on the earlier coordinates before testing this new angle, it is uniform. The angular equalities have measure zero. The initial state is away from either activation cut, and at each nonterminal step the outgoing state on a branch has nonzero slope $2w$ or $-4w$ in the current angle. Hence the later cut equalities also have measure zero.

The measure retained tends to the measure of $S_d$ as $\delta$ decreases to zero. For a fixed positive margin and specified branch and activation choices the conditions define a compact piece. Indeed, on each such piece all the represented angles stay away from the seam $-1/10\equiv9/10$, so the recursion uses continuous functions on closed ranges. This can be applied successively at each coordinate. There are only finitely many pieces, whose union is the desired compact set $S$.

Write $Y_j(X)$ for the represented angle read at step $j$ along a retained path, including the last angle in $(1/6,1/2)$. For a progression follow the three paths from the root. At a step write $Y_1,Y_2,Y_3$ temporarily for the three represented angles there.
Call a step ordinary if the activation choices and branches are common and $Y_1+Y_3=2Y_2$ as real numbers. The last step has just one choice. An ordinary step preserves the torus progression of the tails and the real progression of the states $U$ by (3). At any step following an ordinary prefix,

$$
 m=Y_1+Y_3-2Y_2\in\{-1,0,1\},
$$

since the representatives lie in an interval of length one and the angles are in torus progression. The square defect is

$$
 Y_1^2+Y_3^2-2Y_2^2
     =\tfrac12(Y_1-Y_3)^2+2mY_2+\tfrac12m^2.                             \tag{10}
$$

Consider the first step that fails to be ordinary.

* For $m=1$, (10) gives a gain of at least $1/2-4\ell>0$ since $Y_2>-2\ell$.
* For $m=0$, some endpoint separation in represented angles up to and including this step must be positive. Otherwise all three angles have agreed at every step so far, forcing identical incoming data and the same branch.
* For $m=-1$, such a separation must occur **strictly earlier**. If every earlier endpoint separation were zero, all incoming data would be identical. In particular the three values of $\sigma\ell$ would agree, as would $p$. The terminal interval cannot have this carry. In a nonterminal step,

  $$
  2p<y_1+y_3=2y_2-1<1/2+2p.
  $$

  Hence $y_2>1/2+p$ and $y_1,y_3<1/2+p$ by the lower bounds $y_1,y_3>p$. This is exactly (8), excluded by Corollary 3.

For each fixed first exception, its type and the three path choices, the conditions on the torus progression, the earlier ordinary equalities and the indicated value of $m$ are closed on compact pieces. In the two separation cases the largest of the indicated endpoint separations is a continuous positive function on each nonempty such set. By compactness and finiteness, the separations admit a common positive lower bound. Thus in all exceptional cases there is a square defect at least $b>0$ at some step, with every earlier defect nonnegative. Here $b$ can be fixed for $S$. If no exceptional triple exists, take $b=1$.

Choose $0<\rho<1$ with $2\rho/(1-\rho)<b/2$, and define

$$
                 F(X)=\sum_{j=1}^d \rho^j Y_j(X)^2 .
$$

All square defects have absolute value at most two, including those following an exception. The geometric tail then gives total defect at least $\rho^d b/2$ for every exceptional triple. The sum of squared distances in (9) is at most $d/4$.

If all steps are ordinary, at step $j$ the original endpoint difference has been multiplied modulo one by a common signed power of two whose magnitude divides $K$. It follows that

$$
 \|K(X_{1,j}-X_{3,j})\|_{\mathbb T}
         \le K |Y_j(X_1)-Y_j(X_3)|.
$$

Equation (10) now proves (9) for all triples with

$$
                c=\min\{2\rho^d b/d,\ \rho^d/(2K^2)\}>0.
$$

This proves Lemma 4. $\square$

## 5. Certifying the volume

The two possible nonzero flags give the same volume for any fixed $z$ and depth. To see this, start with the terminal interval of length $1/3$. At a higher step, translating $Y$ to $y$ preserves length without crossing the seam. Equations (2)–(6) show that the choices of branch, the new flag and the normalized state as functions of $y$ depend on the incoming flag only through $i$. The maps $x\mapsto x$ and $x\mapsto\tau-2x$ both preserve uniform measure on the tail, by uniformity of multiplication by two modulo one in each coordinate. This proves the assertion by induction.

For a pair of bounded measurable functions $f=(f_0,f_1)$ on $I$, define a positive linear operator by

$$
(Tf)_i(z)=
\begin{cases}
\displaystyle
 \frac1{2w}\int_A^B f_0(u)\,du+\frac1{4w}\int_D^E f_0(u)\,du,
                    & z\le q_i,\\[6pt]
\displaystyle
 \frac3{4w}\int_{-w/3}^{2w/3} f_1(u)\,du,
                    & z>q_i.
\end{cases}                                                              \tag{11}
$$

Indeed the two absolute slopes for the change of variable $y\mapsto z'$ are $2w$ and $4w$. At an active state the integration intervals agree by (6), so the two weights add. Consequently the untrimmed volume of $S_d$ is

$$
                     \frac13(T^{d-1}\mathbf 1)_0(0),
$$

where both rows of $\mathbf 1$ are constant one.

**Lemma 5.** The continuous positive pair of functions $f$ prescribed below satisfies

$$
                            Tf\ge\lambda f \quad\text{on }I.               \tag{12}
$$

**Certificate and proof.** The two rows of [witness.txt](witness.txt) each contain $n+1$ positive integers $u_{ij}$ indexed by $0\le j\le n$. Prescribe $f_i(-3/8+j/n)=u_{ij}$ and use linear interpolation. The SHA-256 digest of the file with LF line endings is

~~~text
3f34c65e578f7a1968203a4f238dcf487fe23076653844f511a3d028b20e7a83
~~~

All checks use exact arithmetic in [verify.py](verify.py). For $z=-3/8+(j+x)/n$, $0\le j<n$, $0\le x\le1$, the primitive satisfies

$$
  2n\int_{-3/8}^{z} f_i(u)\,du
    =\sum_{l<j}(u_{il}+u_{i,l+1})
             +2x u_{ij}+x^2(u_{i,j+1}-u_{ij}).
$$

The verification uses every grid point and the possible additional breakpoints

$$
               0,\qquad \frac{1}{4a_i},\qquad
                    \frac{1}{4(a_i+g/(2w))}.
$$

These include all switches of the inactive formula. At each cutoff $q_i$ both formulas of (11) are checked, including the limit from the right.

To control the intervals between checks, let $L=n\max_{j<n}|u_{0,j+1}-u_{0j}|$. Between consecutive test points on the inactive part, $A,B,D,E$ are affine with absolute slopes at most $2,4,7,4$, respectively. This follows from (5), since the slope of $p$ there has magnitude at most one. Differentiating an integral with an affine endpoint of slope $b$ contributes a term with Lipschitz constant at most $b^2 L$ to the derivative. The estimate holds even when that endpoint passes a knot of the interpolant. Thus the derivative of the inactive expression in (11) has Lipschitz constant at most

$$
         \frac{L}{2w}\left(4+16+\frac{49+16}{2}\right)<40L .
$$

A function whose derivative has Lipschitz constant $H$ differs from its chord on an interval of length $h$ by at most $Hh^2/8$. Indeed at an interior point, bound the errors of its tangent line at the two endpoints by $H/2$ times the respective squared distances, and take the weighted average for linear interpolation. Here $h\le1/n$, so the allowance $5L/n^2$ suffices. The active expression is constant.

The exact calculation gives the following data.

| Quantity | Value |
|---|---:|
| Least ordinate | $1167892998095$ |
| $L$ | $20688325504000$ |
| $5L/n^2$ | $161627543/1600$ |
| Evaluations, including both cutoff formulas | $64007$ |
| Location of the least adjusted ratio | $i=0,\ z=-5999/16000$ |

More precisely, at every evaluation the verifier finds

$$
      \frac{(Tf)_i(z)-5L/n^2}{f_i(z)}
                \ \ge\ \frac{580517197887}{10^{12}}\ >\ \lambda .
$$

The allowance controls the deviation from the chord of the operator value, while $f_i$ itself is linear on each tested subinterval. Thus (12) holds everywhere, proving the lemma. $\square$

Since $\mathbf 1\ge f/\max_{i,z}f_i(z)$, positivity of $T$ yields the depth-independent lower estimate

$$
             |S_d|\ge \frac{f_0(0)}{3\max_{i,z} f_i(z)}\,\lambda^{d-1},   \tag{13}
$$

where $|\cdot|$ denotes uniform measure.

## 6. Passage to the integers

Fix $C>\sqrt{8\log(1/\lambda)}$. By (13) choose a sufficiently large fixed depth $d$, then by Lemma 4 choose a sufficiently small fixed margin, to obtain a compact set $S$ of measure $\beta$ with

$$
                  0<\alpha=\frac1d\log(1/\beta)<C^2/8.
$$

The terminal coordinate test bounds the measure by $1/3$. Keep the resulting $d,S,F,c,K$ fixed as $N$ grows.

Take a positive multiple $h$ of $d$ with $h\sim\sqrt{2\log N/\alpha}$. Let $Q$ be the least odd integer strictly larger than $N^{1/h}$. For $1\le m\le N$ map $m$ to the $h$ angles

$$
                  X_j(m)=\frac{m}{Q^j}+\theta_j \pmod 1,
                  \qquad 1\le j\le h ,
$$

with independent uniform translations $\theta_j$. Split the coordinates into $h/d$ consecutive blocks of size $d$. For each fixed $m$ the image is uniform, so there exists a single choice of translations placing at least $N\beta^{h/d}$ integers in $S^{h/d}$.

For such an integer let $H(m)$ be the sum of $F$ over its blocks. Partition this bounded range into half-open intervals of length $c/(4Q^2)$. At most $O_{d,S}(hQ^2)$ intervals meet the range.

Suppose three retained integers $m_1,m_2,m_3$ satisfy $m_1+m_3=2m_2$ and lie in a single height interval. Their images are in torus progression in every block. If $\Delta=m_1-m_3\ne0$, there is a least $1\le j\le h$ for which $Q^j$ does not divide $\Delta$, since $Q^h>N$. Then $\Delta=Q^{j-1}a$ with $Q\nmid a$. As $K$ is a power of two and $Q$ is odd,

$$
 \left\|K(X_j(m_1)-X_j(m_3))\right\|_{\mathbb T}
          =\|Ka/Q\|_{\mathbb T}\ge1/Q .
$$

Adding (9) over the blocks gives a total height defect at least $c/Q^2$. Membership in a single height interval makes the defect strictly less than $c/(2Q^2)$, a contradiction. Hence the largest height interval supplies a progression-free set. Since $N^{1/h}<Q\le N^{1/h}+2$,

$$
\begin{aligned}
 \log(N/r_3(N))
 &\le \alpha h+2\log Q+O_{d,S}(\log(2h))\\
 &=\alpha h+\frac{2\log N}{h}+O_{d,S}(\log(2h))\\
 &=(\sqrt{8\alpha}+o(1))\sqrt{\log N}.
\end{aligned}
$$

This proves the claim at every fixed $C$ above the stated threshold.

Finally, for $v=1-\lambda$, the geometric bound on the tail of the logarithm series gives

$$
 \log(1/\lambda)
     \ \le\ \sum_{j=1}^{32}\frac{v^j}{j}
                      +\frac{v^{33}}{33(1-v)}
     \ <\ \frac{(2.08583067)^2}{8}.
$$

The last comparison is rational and is checked in [verify.py](verify.py). This completes the proof of Theorem 1. $\square$

## Reproduction and scope

The manuscript, [witness.txt](witness.txt) and [verify.py](verify.py) contain all the mathematical and computational inputs for the bound. The verifier uses the Python standard library and integer and rational arithmetic throughout the check. Run the following command from the directory containing the files.

~~~sh
python3 -B verify.py
~~~

The expected output is recorded in [verification.txt](verification.txt). The script checks the finite certificate and scalar inequalities. The geometry, extension from the finite grid, and transfer to integers are proved in the text. No formal verification of these arguments or assertion of optimality is claimed.

## Acknowledgments

GPT-6.3 Astra (OpenAI) and Claude Fable 5.2 (Anthropic) served as AI research assistants. The earlier constructions and calculations used for comparison are credited in Section 1.
