# Exponential sampling barriers inside a single blob

**Status: Partial.** Progress on **`tinnik.3`**: when can the internal structure of a complex
phylogenetic blob be inferred despite noise?

The explicit rare-route lower bounds and promised-pair testing results are **Claimed** within the stated models. A general practical-identifiability characterization remains open; see [STATUS.md](STATUS.md).

## Result

For every `r >= 1`, the draft constructs two rooted binary networks on `r+3`
taxa. Every inheritance probability is `1/2`, all coalescent edge lengths lie
in `{tau, 2 tau}`, and all `r` reticulations belong to **one blob**. Both trees
of blobs are the same star. The internal attachment differs.

Only one lineage descends from the reticulation chain. The attachment that
distinguishes the two alternatives is reached with probability `epsilon=2^-r`.
Consequently any decision procedure after a common observation channel has
average error at least

```
(1 - 2^-r)^M / 2
```

on `M` independent loci. Direct observation of the displayed metric trees
attains this bound, so error at most `1/4` requires at least `2^(r-1)` loci.
The paper explains the application to the NMSC, including metric genealogies,
and to sequences through its explicit one-lineage conditional-tree argument.

One fixed gene quartet has a stronger sampling penalty. At `tau=log(2)`, its
two exact laws, in order `AB|CX, AX|BC, BX|AC`, are

```
P = (2/3 - epsilon/3, 1/6 + 5 epsilon/12, 1/6 - epsilon/12),
Q = (2/3 - epsilon/3, 1/6 - epsilon/12, 1/6 + 5 epsilon/12).
```

Its optimal sample complexity at average error `1/8` is **Theta(4^r)**. The
proved necessary bound is `M >= 2^(2r-1)`. A likelihood test compares the last
two quartet counts and uses a fair tie break. Its error is bounded by
`(1 - 4^-r/6)^M / 2`.

This fixed-quartet result does not assert a `4^r` lower bound for the full
quartet table. The full-data lower bound is the rare-route bound above.

## Read and reproduce

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact paper–Lean map](COVERAGE.md).
- [Research record and remaining questions](RESEARCH_RECORD.md).
- [Verification status](VERIFICATION.md).
- [Independent source review](REVIEW.md) and [selection and parked investigations](SELECTION.md).
- [Main Lean import](lean/RareRoute/Main.lean).
- [Independent Challenge](lean/palomar/RareRoute/Challenge.lean),
  [Solution](lean/palomar/RareRoute/Solution.lean),
  [Comparator configuration](lean/palomar/RareRoute/comparator.json), and
  [v0.4 metadata](lean/palomar/RareRoute/formalization.yaml).

Run the independent finite checks from this directory:

```sh
python checks/independent_graph_check.py
python checks/verify_statistics.py
python checks/quartet_test.py 100 27 19
python lean/scripts/sync_palomar.py --check
python checks/audit_sources.py
```

The graph check starts from literal arcs, enumerates the retained switching
graphs, prunes them, and derives quartet probabilities from actual path
lengths. The statistical check uses exact rational multinomial probabilities,
independently evaluates the optimal test, and checks the stated bounds.

The following formal checks are prepared **but were not executed**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RareRoute/comparator.json
```

Lean/Mathlib are pinned to `v4.37.0-rc1`; the manifest pins Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The project path for a Palomar handoff
is `tinnik.3-rare-route-barrier/lean`. No submission has been made.

## Formal and mathematical scope

The source-reviewed draft proves the literal graph certificates, actual
selected-parent traces, explicit prune/suppress computation, weighted-tree
distance extraction, finite routing law, and the testing inequalities.
The Challenge imports only Mathlib and copies the statement definitions;
the Solution contains complete proof terms via the library. Deliberate holes
occur only in the independent Challenge.

The standard MSC quartet formula is background. The finite decision-channel
theorem permits arbitrary downstream observations, but this package does not
implement the full continuous network coalescent, measure-theoretic
conditioning, or a substitution-model likelihood in Lean. The paper spells out
the one-lineage application and distinguishes it from the formal finite law.

**No Lean compilation, kernel replay, runtime axiom audit, Comparator/NanoDa
acceptance, external Palomar submission, or human peer review is claimed.**

## Boundaries

The networks contain consecutive reticulations and are not tree-child. The
two specified parameter choices are distinguishable; this does not establish
global identifiability over all networks with free numerical parameters.
This is a result about **internal blob reconstruction**. Both alternatives
have the same known star tree of blobs.

The broad source question remains open. Earlier work on dependent-quartet
tests, B-quartet closure, dense quarnet reconstruction, generic model
identifiability and pairwise-distance collisions is not repeated here.

## Credits

The-Anh Vu-Le directed the work. OpenAI ChatGPT agents developed the construction,
proofs, Lean source drafts, independent checks and manuscript. See the metadata
for automation and review details. License: Apache-2.0.
