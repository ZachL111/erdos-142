# Lean supplement to Weighted sampling for three-term progressions

The source uses Lean 4.33.1 and imports only its core library.
Run the following commands in the directory containing the paper.

```sh
python3 -I -B verify.py
sh lean/check.sh
```

The first command reconstructs [Inputs.lean](Inputs.lean) and
[Totals.lean](Totals.lean) in memory from the two exact tables
and compares both byte for byte. It then runs the continuous
comparison. The shell script compiles all four modules in a
temporary build directory, checks the version and examines
the reported axioms of each theorem. No external solver or
mathematics library is needed.

## The finite checks

[Columns.lean](Columns.lean) specifies the predicates. Each
column has a positive integer denominator $U$ which clears the
input decimals, including the weights, and all additional
rational coefficients needed at a column test. The bounds
on $\nu$ in the theorem statements are in thousandths and
the parameter $t$ is in hundred-thousandths. All the
corresponding fields of the input records are scaled by $U$.

On a row of type C the fields after its mass represent
$\lambda_c,r_c,\theta,y,\sigma$ in that order, with the identities
checked by cross multiplication. The parameter of a T row is
$\gamma$. Its first two fields after the mass are $\lambda$ and
$w_0$. The predicate `empirical` checks the defining minimum
by both upper inequalities and equality in at least one. The
second cut on a Z row is stored in the parameter field.

If $M$ is the sum of the integer masses of the five test types,
normalization divides each integer mass by $M$. The coefficient
comparisons have common positive denominator $6U^2 M$. The two
auxiliary masses lie outside $M$. In particular the R row
contributes the signed value $1-2a$ to the entropy coefficient.

Theorems `column_1` through `column_6` check the grid predicates,
the row predicates and the four coefficient margins in Section 10.
The last case uses `seventh` and `seventh_floor`. The theorem
`cap_bound` covers the whole size range. Theorems `hinge` and
`allocation` justify the removal of the predictor, the latter
for any finite list of feasible shares of a line's slope. The
theorem `budget` gives the signed combination with the actual
balance error, assuming the summed cubic deficit is at most the
available surplus. In the paper this hypothesis can be applied
after taking the minimum with the surplus and charging the small
excess as error.

## Lower bounds on triangles

[Affine.lean](Affine.lean) works with integer homogeneous
coordinates. The three entries of an atom are signed affine
values at the vertices. An evaluation point has nonnegative
integer barycentric weights with positive sum. All operations
are positively homogeneous, so a common positive denominator
can be cleared.

* `Formula.lower` handles a formula made of additions,
  nonnegative integer scalings, minima and maxima. A maximum
  selects one child on the entire triangle.
* `Formula.leaf` gives strict positivity when the three values
  of the affine lower bound are strictly positive.
* `Formula.bisect` combines both children of a midpoint split.
  The selected edge has the first two coordinates.

Section 10 describes the reduction to these integer rules,
including the propagation of signs, coverage of the polygon
and passage to real arguments. Python verifies the particular
subdivisions. The supplement does not formalize the execution
of that program or the analytic proof of Theorem 1.1.
