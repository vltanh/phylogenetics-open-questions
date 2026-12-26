# Verification and review record

## Mathematical review

The coordinating agent independently reviewed the finite projection-splitting
argument, the positive-weight Boolean extremality step, and injectivity of the
left multiplication maps. These give a proof for every finite state set and all
real probability coefficients. The deterministic phylogenetic obstruction was
checked directly in the primary Delucchi–Hoessly–Paolini manuscript, Lemma 2.9.

The proof source follows those steps without assuming a spectral representation,
determinism, a pre-existing semilattice, or the conclusion as an input hypothesis.
The separate transfer theorem explicitly assumes only the prior deterministic
obstruction needed for its application.

## Source review and exact checks

The Lean author reviewed theorem statements, quantifiers, matrix multiplication
orientation, sum manipulation, map evaluation, equality directions and library
signatures against the pinned Mathlib source. Review corrected the implicit-argument
usage of `Finset.sum_smul`, made empirical nonnegativity depend directly on the
weight hypothesis, and made the positive denominators in pooling explicit.

`checks/verify.py` independently uses exact integer/fraction arithmetic. It
enumerates 8,728 probability tables, checks stochastic associativity and the
operator identities directly, and finds only deterministic associative cases.
It also checks 1,920 empirical pushforward cases, 444 unanimous-feature cases,
3,375 mass-pooling identities, and the equal-weight associativity failure of
total variation distance 1/4. These finite computations are not a proof of the
unrestricted theorem.

`checks/source_audit.py` checks all 36 Challenge/Solution theorem headers,
literal generation from the library, absence of source admissions outside the
Challenge, Mathlib-only standalone imports, exact dependency pins and v0.4
metadata. Its report is `checks/source_audit.json`. It is a textual audit,
not Lean elaboration or a kernel dependency audit.

## Remaining boundaries

No Lean compiler, kernel axiom collector, Comparator or Palomar service was run;
the supplied `lean/scripts/Audit.lean` is an unexecuted future audit entry point.
No human peer review is claimed. The primary paper *Probabilistic groupoids*
was only available through indexed excerpts after full-PDF retrieval failed,
so publication-priority review remains incomplete. These limitations accompany
the **Claimed** theorem and **Partial** catalogue classification throughout the
package.


## Continuation review and checks

The coordinating agent independently reviewed the persistent-priority
construction, the literal four-taxon restrictions, both symmetry bounds,
the cluster cover and the total-variation argument. Source review found no
mathematical defect; no compilation was performed. Binary input validity is
explicitly encoded through two-child cluster splits, while outputs may be
unresolved. The proof needs only duplicate deletion for `[A,A,B]`.

New exact checks enumerate all 24 permutations and all 15 nonempty subsets of
four abstract states: 1,536 associativity identities, 5,400 grouping identities
and 360 neutral-law comparisons. The tree checks enumerate all 26 rooted
four-taxon hierarchies, including 15 binary hierarchies. They verify the three
binary inputs, three profile symmetries, all 26 cover instances and 312
restriction/triple identities. The random-priority witness has restriction
error `1/6`, consistent with the general lower bound `1/12`.

The quantitative proof is analytic. Exploratory LP discovery is not included
as a proof dependency, and no optimality claim is made for the constants.
The original weaker refinement-stability coupling remains outside the no-go.
