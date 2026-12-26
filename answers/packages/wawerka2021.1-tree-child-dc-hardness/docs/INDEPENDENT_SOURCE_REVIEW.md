# Independent mathematical and Lean-source review

Status: source reviewed and verified on the pinned toolchain. All 26 Comparator targets pass NanoDa and Lean default kernels; the enforcing audit passes all 930 library/Solution declarations. See `VERIFICATION.md` for exact scope and fidelity checks.

The review followed the concrete chain through `Defs`, `Network`, `Paths`,
`Cost`, `Reduction`, and `Count`, rather than accepting an assumed graph-cost
identity. The tagged adjacency lists, selected-parent map, and local unrolling
equations define the actual suppressed switching. Strict ranks prove acyclicity
and make the unrolling unique. Explicit root paths are realized in that tree;
the complete leaf count and coverage prove that species labels are unique.
Consequently the common-prefix calculation uses actual species-tree paths.

The signed deep-coalescence expression telescopes on the literal gene tree.
Its coverage and edge gadgets give the claimed base, bounded correction, and
sum of LCA depths. The same-arm and different-arm bounds then imply the integer
gap and both directions of `reduction_iff`. The nonnegative threshold and exact
polynomial output counts were checked algebraically. There is no assumed
oracle for the constructed cost. All statements allow the zero-size boundary
cases admitted by their signatures.

Source repairs made during this review include the Mathlib name
`TransGen.to_reflTransGen`, explicit list-membership reduction before endpoint
substitution, explicit taxon case splits, selected-parent lemmas for stem
unrolling, and explicit branch cases for leaf-path concatenation. Several
tactic sequences were made safe when `simp` closes the goal early. Relevant
relation, finite-sum, and finite-cardinality APIs were inspected in local
Mathlib source; that inspection does not replace elaboration.

Two alignment lemmas were added. `arc_not_shortcut` excludes every alternative
path of at least two arcs using the proved temporal parent incomparability and
the unique parent of each nonreticulation vertex. `reticulation_count` counts
the actual reticulation subtype using an explicit equivalence with
`Fin n ⊕ Fin n`, proving the stated value `2*n`.

The remaining verification step is compilation against the declared Lean and
Mathlib versions. Finite-case automation and simplifier elaboration therefore
remain draft-proof risks, although no mathematical bridge is omitted or
introduced as an assumption. No `sorry`, `admit`, or custom axiom occurs in the
reviewed proof source.
