# Mathematical, source and release audit

## Primary sources

- [Dondi–El-Mabrouk–Swenson 2014, author PDF](https://www.lirmm.fr/~swenson/papers/2014-DondiReconciliationComplexityAlgorithms.pdf): original MD-consistency and species-removal model, fixed-parameter algorithm and open kernelization question.
- [Fortnow–Santhanam 2011](https://doi.org/10.1016/j.jcss.2010.06.007): external no-compression theorem for CNF satisfiability parameterized by its number of variables, unless NP is contained in coNP/poly.
- [Valiant 1979](https://doi.org/10.1016/0304-3975(79)90044-6), Lemma 3.2: parsimonious completeness of counting satisfying assignments.

## Proof review

1. Each variable block contains n+1 distinct guard species, so a budget of n cannot erase its guard side. Keeping both literals leaves a genuine NAD node.
2. The n disjoint literal pairs force exactly n deletions. Thus the solution cannot spend budget deleting a global anchor, a guard or the shared joining label.
3. Clause child trees are actual restrictions of the species tree. Both retain labels on opposite root sides, and their shared labels are exactly the surviving clause literals.
4. All block connectors are apparent via h. Wrappers are separated by the species-root split. The background block ensures full species sampling.
5. The repair map and decoder are inverse on solutions. Empty, tautological and repeated clauses need no exceptional reduction rule.
6. The parameter n is the number of variables, not the number of clauses. Clause widths are unrestricted in the compression reduction. There is no hidden bound on multiplicity.
7. The claimed complexity result is conditional on the classical SAT compression theorem; polynomial-time composition and the finite construction bound are made explicit. No unsupported collapse theorem is asserted in Lean.

Two other agents independently reviewed the reduction. A separate agent reviewed all six Lean modules, repaired the compression language's input-validity guard, and made a propositional set-intersection simplification explicit. The root reviewed the changed source and the exact target signatures.

## Computational evidence

`checks/verify.py` constructs conventional binary trees and checks the original LCA-based NAD definition. This is separate from the cut formulation used in Lean. It enumerates all deletion sets within the budget and compares them with independent truth assignments.

The committed report covers 98 formulas, 26,362 deletion sets and 196 exact assignment/repair pairs. It checks full species sampling, the exact species count, and equality of results with a fixed or restricted species tree. Small zero-variable and one-variable formulas are exhaustively enumerated; larger tests are deterministic randomized formulas on two and three variables.

## Formal and release status

There are 72 source theorems across six modules and 11 exact Palomar targets. The eight numbered paper statements match their designated targets. The library/Solution contain no admissions or custom axioms; the Challenge contains intentional placeholders. The official v0.4 schema, pinned dependency metadata, target synchronization and deterministic archive bytes are checked.

Lean elaboration, compilation, kernel verification, Comparator, NanoDa and Palomar submission have not been performed. Source review and finite tests are not machine verification. Final human review and bibliographic priority confirmation remain pending.

The five-page PDF was built with pdfLaTeX and all pages were visually inspected. The final build has no undefined references or overfull boxes.
