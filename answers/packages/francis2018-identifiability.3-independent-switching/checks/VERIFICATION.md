# Verification record

## Source conventions

[Francis and Moulton](https://ueaeprints.uea.ac.uk/id/eprint/66480/4/Accepted_manuscript.pdf) use embedded trees with the edge counts of the retained resolution. Suppression in a cherry reduction acts on the graph between history steps. It would change the emission law if applied to the resolved tree before mutation. Corollary 6.3 specifies the root restriction and a fixed reticulation count. Section 7 asks about independent switch probabilities.

[Alexandrovich, Holzmann and Leister](https://doi.org/10.1093/biomet/asw001) establish a distinct-emission result for ergodic full-rank chains. Here the transition is symmetric, the initial law is uniform and reversibility supplies the Gram forms. The cutoff proof uses the finite-span argument of [Kiefer and coauthors, Proposition 3.1](https://lmcs.episciences.org/908/pdf). These references supply context. The Lean proof derives the symmetric identification and cutoff results directly.

## Mathematical checks

* Compare a pair of histories at potentially different fidelities. Each has a deterministic leaf pair, and the pairs can differ. The nonconstant case uses strict variance and a weighted maximum bound on every low row, followed by induction through the high rows. In the constant case proportional exponents would identify the full conditional distributions, which calibration excludes for distinct ordered histories.
* The determinant can have roots that fail the original equations. The exceptional projection requires a common positive rival fidelity and agreement of every pair mean. It depends only on the histories and therefore applies to every switch vector.
* Even a half rate gives a positive residual coefficient in the landmark calculation. The moment at a deterministic flip may vanish, but division is by the moment with that coordinate frozen and the preceding rates fixed. The latter is positive.
* A nonsingular separated model is minimal among symmetric realizations. For persistent states differing at a given coordinate, the landmark test has a fixed strict direction at every setting of the fresh bits. This justifies the reduced comparison despite possible dependence among emission rows.
* At fixed fresh subsets, equality of the conditional row sets gives a unique matching. When all persistent rates are zero this matching automatically preserves transitions. For other rates, only pairs of Walsh characters with nonzero overlap constrain the biases. Equality of their products splits into parity and log-magnitude equations, including at the endpoints.

## Executable checks

[verify.py](verify.py) compares recursive probabilities with hidden-path enumeration, checks observable forms and ranks, tests the explicit inverse and fresh-coordinate averaging and exercises the binary fibre.

[verify_profiles.py](verify_profiles.py) compares the exact polynomial determinant with direct elimination on the full matrix. It tests artificial arrays with a genuine interior cross match. The arrays exercise both the variable and constant cross-distance branches. They do not purport to be graph examples.

For legal expansions on leaf sets of size two through four the script computes distances in every resolution, checks anchors and landmarks, and screens pairs of graph profiles. Opposite strict orders of pair observations exclude a match. On remaining comparisons a deterministic pair of the rival gives an equation for a power of its fidelity. Each pair supplies a necessary elimination determinant by substituting its generating polynomial for the low-row diagonal. A common interior root is necessary. Polynomial gcd and exact Sturm variations test this condition. This finite exercise lies outside the universal Lean arguments.

The binary tree test sums all assignments using pruning, applies independent flip masks, marginalizes the resulting adjacent-pattern table and reconstructs the unknown fidelity and named rates. Tests use the Python standard library and rational arithmetic.

[verify_conditioned.py](verify_conditioned.py) uses direct branch pruning of centered letter products. It compares the binary pair and quartet moments and ternary triple moments with path calculations. On labelled networks through four leaves it searches for opposing paths after each earlier assignment and tests every subset of fresh coordinates. At a potential crossing it checks the cell identities after averaging earlier local choices, the two alternatives for the fourth leaf's ascent, the opposite signs and the determinant of the averaged scores. It permits the witnessing assignment to depend on the persistent coordinates. A larger network with a root diamond, a triangle and reticulations spanning branches tests the binary and four-letter calculations at rational fidelities near both endpoints and in the interior.

[verify_collisions.py](verify_collisions.py) tests the overlap equations and sign and cost systems against direct transition comparisons, including a nonlinear permutation and repeated eigenvalues. It checks root isolation with repeated factors, profiles matching at different fidelities and a comparison of polynomial values differing by an exact rational perturbation. It compares conditional rows with independent binary pruning, tests permutations under vertex renaming and checks that freezing the persistent coordinates realizes matched row sets.

[verify_six.py](verify_six.py) is a separate finite certificate outside Lean. It reverses cherry reductions, enumerates all resolutions of each shape and compares every leaf labelling compatible with the order of the pair observations. The sweep includes the crossings of the pair polynomials as well as the intervals between them. Integer elimination and Descartes' rule exclude matches at all pairs of fidelities in the open unit interval for distinct graphs on two through six leaves. A synthetic coincidence at unequal fidelities tests that the elimination retains a genuine match in both directions. The script requires Python assertions.

## Computing the rate systems

Use `collision_systems(left, right, k)` in [collisions.py](collisions.py) for distinct source networks on the same labelled leaves and alphabet size `k >= 2`. Represent networks by directed edge sets as in [networks.py](networks.py). The iterator filters possible pairs of fidelities by [exact algebraic comparison](algebraic.py) and computes the matching of the conditional rows for each choice of fresh subsets. The procedure enumerates single-site patterns. Its cost can grow rapidly with the number of leaves or reticulations.

Each output gives the fidelities as pairs of an isolated root and a positive exponent. The fidelity is the specified power of the root. The fresh masks and full rate vectors use the reticulation order in `assignment_data`, with a one in the mask for each half rate. The permutation acts on the lexicographically ordered persistent assignments. The matrix columns correspond to the left persistent rates followed by the right persistent rates. The trivial zero row is omitted. Apply this matrix modulo two to the sign bits and over the reals to the nonnegative costs. The method `accepts(p, q)` checks full rational rate vectors by exact products of biases without computing logarithms.

## Formal boundary

The [map](../docs/FORMALIZATION.md) identifies the formal statements. The declaration audit follows the proofs and restricts axioms to `propext`, `Classical.choice` and `Quot.sound`. The Challenge imports definition modules and has deliberate proof placeholders. The Solution uses the proved declarations. Comparator checks the exported terms with Lean, verified Con-Ron and NanoDa. The manuscript route check compares numbered dependencies with the proof audit. The channel results require the path, integer or quartet conditions in the formalization map. Their derivation on directed graphs and the computational enumeration are independent of these kernel checks. In particular, the binary attachment identity is a kernel target. Its use as a replacement inside a resolved network is a graph argument in the manuscript.
