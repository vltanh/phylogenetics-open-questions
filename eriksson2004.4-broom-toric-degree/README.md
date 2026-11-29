# Degree-n obstructions in homogeneous phylogenetic broom models

**Question:** `eriksson2004.4`, Eriksson, ISSAC 2004. **Status:** research proof and source-reviewed, uncompiled Lean draft; prepared for Palomar review.

For every `n ≥ 3`, the fully observed homogeneous binary model on the tree consisting of a root, one child, and `n−2` children of that child needs degree-`n` toric generators. The argument gives **`2(n−2)` distinct multidegrees**, each requiring its own degree-`n` binomial in any binomial generating set. It also rules out generating the ideal by arbitrary polynomials of degrees below `n`.

This proves the requested degree-`n` necessity for the family identified by Eriksson. It does not give an upper bound on all minimal-generator degrees or a complete Markov basis. At `n=2` the model is a single edge, its four columns are independent, and its toric ideal is zero; the nontrivial assertion starts at `n=3`.

## Result and proof

Put `m=n−2`. After identifying leaf permutations, denote the columns by `A_k`, `B_k`, `C_k`, `D_k` for ancestral states `00`, `10`, `01`, `11`, with `k` leaves in state 1. For each `1 ≤ q ≤ m`, the complete transition-count fiber at

```text
(m(m+1), 0, 2m−q+1, q+1)
```

consists of

```text
R = B_0^(m+1) D_q
L = A_0^m D_i D_j, where i+j+1=q.
```

The zero `01` count restricts every monomial in this fiber to the explicit face using `A_0`, `B_0`, and `D_k`. The degree and `00` equations then force exactly one or two `D` factors, giving the displayed complete list. No left monomial shares a variable with `R`. A move from `R` to the left side therefore has no common context and must replace the entire degree-`n` monomial. Quadratic moves connect the left side. State interchange supplies `m` further distinct obstructed multidegrees.

The full model has `2^n` variables, including different assignments with identical columns. Its formal theorem retains leaf subsets and maps every raw replacement to a replacement of the same degree after compression. Consequently the obstruction survives linear moves between duplicate columns.

For `q=1` and `q=2`, the compressed fibers have exactly two monomials. Their binomials and state-interchanged copies give four indispensable compressed binomials for `n≥4`, and two for `n=3`. A particular binomial in the original variables is **not** asserted to be indispensable when duplicate columns provide different representatives.

## Paper and Lean scope

- [Draft paper source](docs/paper.tex); the integrated PR also includes `docs/paper.pdf`.
- [Definitions](lean/BroomToric/Defs.lean): explicit columns, nonnegative monomials, fibers, moves, full observed assignments, state interchange.
- [Fiber and move proofs](lean/BroomToric/Main.lean): Theorems 1–2, two-point fibers, redundant degree coordinate.
- [Full-variable proof](lean/BroomToric/FullModel.lean): Theorem 3, including the degree-preserving collapse of arbitrary move chains.
- [Symmetry proof](lean/BroomToric/Symmetry.lean): Theorem 4 and exactly `2m` distinct grades.
- [Primary sources and research scope](docs/SOURCES.md).
- [Verification record](VERIFY.md).

Every numbered theorem in the paper has matching Lean statements and source proofs. The algebraic consequence uses the classical Markov-basis/toric-generation theorem of Diaconis and Sturmfels, Theorem 3.1, together with the paper's elementary multigrading argument. **Polynomial ideals and this classical bridge are outside the Lean formalization.** No new fiber or obstruction theorem is placed in the hypotheses.

The source model observes every node, fixes the uniform root factor, and treats all four transition entries as independent. It is not the hidden-node model, the model with independent initial-state parameters, or a theorem resolving the binary-branching quadratic conjecture.

## Verification completed

**Lean compilation and kernel verification were not run.** The draft has no source proof placeholders outside the intentional Palomar Challenge. Elaboration, kernel axiom audit, Comparator and NanoDa remain pending. No human line-by-line review, original-author endorsement, external submission or acceptance is claimed.

The independent [Python checker](checks/verify.py) constructs columns directly by counting transitions on the actual graph, enumerates entire nonnegative fibers, and checks connectivity after cancellation of common factors. Its [recorded results](checks/results.json) are:

| Check | Completed range | Result |
|---|---|---|
| Complete compressed fibers | `m=1…12`, all `1≤q≤m` | 78 fibers; exact classification and two components |
| Complete original-variable fibers | `m=1…6`, all `1≤q≤m` | 21 fibers; exact classification and two components |
| Graph-derived columns | 32,760 binary state assignments | Agree with the model columns |
| Palomar source checks | 23 targets | Exact library/Challenge/Solution signatures and shared definitions |

These finite checks supplement the uniform mathematical argument. They do not certify Lean elaboration.

Run the completed source-only checks from this directory:

```bash
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
python lean/scripts/check_package.py
```

## Palomar package

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`:

- [Challenge](lean/palomar/BroomToric/Challenge.lean) imports only Mathlib and carries the verbatim shared definitions plus 23 intended proof holes.
- [Solution](lean/palomar/BroomToric/Solution.lean) imports the substantive library and proves the exact same signatures.
- [Comparator configuration](lean/palomar/BroomToric/comparator.json) lists all 23 targets and permits only the standard `propext`, `Quot.sound`, and `Classical.choice` axioms; that is a configuration, not an executed audit.
- [Formalization metadata](lean/palomar/BroomToric/formalization.yaml) records `source-reviewed-draft` / `agent-reviewed/uncompiled` and the precise formalization boundary.
- [Future axiom audit](lean/scripts/Audit.lean) is provided but was not executed.

Lean is pinned to `leanprover/lean4:v4.37.0-rc1`; the Mathlib manifest pins commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The package is ready for submission as an explicitly uncompiled research draft, with the remaining validation status disclosed. Any process requiring a successful kernel build still needs that step.

## Remaining work

Determine a complete Markov basis for the broom family and an upper bound on all its minimal-generator degrees. Extend the obstruction or find bounded-degree results for other rooted topologies, especially the separate binary-branching case. Formalize the polynomial-ideal bridge if a fully internal Lean statement about ideal generators is desired. Seek independent mathematical and Lean review before treating the research claim as settled literature.
