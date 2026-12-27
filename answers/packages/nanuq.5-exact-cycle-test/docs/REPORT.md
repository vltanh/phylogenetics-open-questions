# Scope and audit

[Allman, Baños and Rhodes, p. 19](https://doi.org/10.1186/s13015-019-0159-2) ask for an optional test of a quartet three-cycle with two sampled descendants of the hybrid. The [paper](paper.pdf) and [R interface](../NANUQ32.R) test compatibility with the closure of the attainable segments, including the singular crossing. The [MSCquartets](https://cran.r-project.org/package=MSCquartets) integration is a local wrapper around its public `NANUQ` entry point. Distribution in a release of MSCquartets is a decision for its maintainers.

## Sampling and interpretation

The counts at a fixed quartet must be multinomial with a common probability vector, arising for example from independent correctly resolved gene quartets. Omitting unresolved loci is appropriate only if this law holds for the retained observations at their analyzed total. A matrix alone cannot establish the sampling law. Selection, linkage and errors in inferred gene trees need separate justification.

The ordinary tree and star tests are inputs to the screening rule. A retained four-cycle call requires rejection by the exact test. Even if the other selection steps are data-dependent, the joint bound applies to false four-cycle calls with the stated unconditional null marginals. Use the full prespecified family when allocating levels. Conditioning on candidates alone can change the marginals. The rule gives no error guarantee for the inferred splits graph.

A three-cycle vector can equally well be a tree or four-cycle vector. The competing positive four-cycle images have dense union, ruling out a uniformly informative finite test in the reverse direction. The non-identifiability result uses one quartet. Overlapping quartets and additional sampling can convey other information.

## Formal scope

The [proof map](FORMALIZATION.md) distinguishes the formal results from these model inputs and implementation arguments.

* The isolated three-cycle formula uses independent lineage inheritance, finite positive lengths expressed through survival factors, and the formula of NANUQ Fig. 5(L). The four-cycle parameterization is the relabelled formula of [Baños, Example 4](https://arxiv.org/abs/1711.10545v1). Derivation from the coalescent process and the binary level-one containment of NANUQ Proposition 9 are literature inputs. Lean proves the image, inverse, overlap and dense-image implications from the displayed formulas.
* The statistical statements use the count law explicitly, including its combinatorial weights. Lean proves the row enumeration, normalization, fitted likelihoods, exact likelihood-ratio calibration, finite power and familywise bounds. The family theorem assumes the joint law has the prescribed marginals. It does not require independent quartets.
* The restriction formula, convex profiles, interval property, sign certificate implication and strict positivity width bound are kernel checked. The polynomial gcd construction, endpoint factors in the termination argument, arithmetic costs, example computations, and the Python and R programs are checked outside Lean. The [sign checker](../certificate.py) verifies exact rational identities and interval control signs independently of how the factors were found.
* Challenge contains intentional holes. Solution and the library pass the declaration audit. Comparator accepts the independent exports using Lean, nanoda and verified con-ron. The [dependency table](paper_routes.tsv) matches the theorem references in the manuscript. See the [verification guide](VERIFICATION.md).

The substitution option bounds changes of resolution without changing the row total. It allows arbitrary dependence between mistakes as long as the supplied probability of exceeding the budgets is valid. The balanced branch comparison, monotonicity and probability bounds are formalized. Converting the substitution count to the coordinate intervals, searching them and assigning a budget to real data are outside the Lean statements.
