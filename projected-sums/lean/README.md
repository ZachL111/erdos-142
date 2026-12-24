# Lean supplement to Projected sums and three-term progressions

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

For a row of type C, the fields after its mass represent
$\lambda_c,r_*,\theta,y,\sigma$ in that order. The predicate
`projected` checks the identities for them by cross multiplication.
If $M$ is the sum of the integer masses of the ordinary rows,
normalization divides each integer mass by $M$. In the
coefficient comparisons the common positive denominator is
$6U^2 M$. The two special masses lie outside $M$.

Theorems `column_1` through `column_8` use kernel reduction to
check the grid, all row predicates and the four coefficient
margins of Section 12. The last case is checked separately
by `ninth` and `ninth_floor`. The theorem `cap_bound` applies
to the whole range of the size variable. The theorem `budget` gives
the final signed combination, keeping the error in the balance and
separating active and omitted prices.

## The lower-bound rules

[Affine.lean](Affine.lean) proves an interpolation result for
expressions on a tetrahedron. The four coordinates of an atom
are the values of a signed affine form at the vertices. The
coordinates of the evaluation point are nonnegative integer
barycentric weights with positive sum. A shared positive
denominator can be cleared because every operation is
positively homogeneous.

* `Formula.lower` proves the affine lower bound for every formula
  built from addition, multiplication by a nonnegative integer,
  minimum and maximum. For a maximum it chooses one child for
  the entire tetrahedron.
* `Formula.leaf` proves strict positivity from four strictly
  positive values of that bound.
* `Formula.bisect` combines the two midpoint children. The selected
  edge is named by the first two positions.
* `Formula.prism` combines the three tetrahedra in a triangular
  prism. The atoms on the prism are given by their three bottom
  values and their common increment to the top.

These rules concern the homogeneous integer formulation.
The reduction to that formulation, including sign propagation,
the division of the original domain into prisms, and the passage
to real coordinates are explained in Section 12. The individual
subdivisions are verified by the Python program. Neither that
program nor the analytic reduction to the four price estimates
is formalized in Lean. This supplement does not prove Theorem 1.1.
