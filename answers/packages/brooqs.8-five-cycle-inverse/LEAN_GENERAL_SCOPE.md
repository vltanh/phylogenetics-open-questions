# General-cycle Lean / paper alignment

The **five- and six-component** packages have 25 and 14 independent Palomar targets respectively. The **all-size extension** adds 14 targets. Challenge copies shared definitions exactly and imports Mathlib only; Solution delegates to the algebraic source implementation.

These new targets cover the middle-pair rational inverse and uniqueness, the seven-cycle scalar uniqueness, the mixture coefficient algebra, positive inheritance-gap sums, exact endpoint reconstruction and uniqueness, and the rational recurrence step. The manuscript's universal quartet-counting lemma is hand-proved, and exact finite checks independently cover its cases; it is **not yet kernel-formalized** as a theorem about the full coalescent quartet collection. The finite-sample Hoeffding bound is classical and likewise not formalized.

**Status:** source-review only, no Lean compilation, kernel axiom audit, Comparator/NanoDa or Palomar submission. Challenge proof holes are intentional; implementation and Solution contain no intentional holes. This package is suitable for later formal verification, not a claim that all manuscript assertions have a completed Lean proof.
