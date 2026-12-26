# Formal scope

| Manuscript claim | Lean declaration and scope |
| --- | --- |
| The two-locus diagonal law | `LocusHeights.pair_diagonal_formula` proves the exact initial entry of the finite first-resolution system. |
| Equation (4), simultaneous three-locus resolution | `LocusHeights.triple_diagonal_formula` proves the rational ratio for the fixed affine matrix and absorption vector. |
| Equation (5), simultaneous resolution under the spatial Markov model | `LocusHeights.spatial_diagonal_formula` proves the rational ratio for the Kronecker-sum system. |
| The strict diagonal deficit theorem | `LocusHeights.strict_diagonal_deficit` proves the inequality for all nonnegative interval rates and characterizes equality. |

The polynomial certificate checks each row of each linear system identically as a polynomial, using the integer vector and denominator supplied in the archive. Positive row sums and nonpositive off-diagonal entries give invertibility at nonnegative rates. The certificate then checks the sign of the cross-multiplied gap. The exact generation of the affine matrices from lineage events is checked in Python, along with the product moments and separate diagonal probability formulas.

The manuscript proves the fixed-locus projection, the continuous-time reward transform and its moment recurrence, and the interpretation of the absorbing systems. The general moment formulas and the continuous-time argument are outside the formal matrix certificates.
