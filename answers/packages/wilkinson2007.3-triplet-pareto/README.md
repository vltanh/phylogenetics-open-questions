# Triplet-fit consensus can contradict a unanimous rooted triple

**Question:** [`wilkinson2007.3`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), posed by Wilkinson, Cotton, Lapointe and Pisani (2007). The same example answers the unstarred binary-input co-Pareto part of `wilkinson2007.6`.

Three equally weighted binary trees on six taxa all display `01|2`, yet a globally optimal triplet-fit tree displays the incompatible and unsupported triple `02|1`. The optimum is **36 of 60** input-triple occurrences. This refutes the assertion that every optimum preserves every unanimous triple. It does not prove that every optimum violates unanimity: the three inputs also attain 36.

## Files

- [Draft paper](docs/paper.pdf), [LaTeX source](docs/paper.tex).
- `lean/TripletPareto/Defs.lean`: rooted trees, six-bit leaf sets, display, input profile, score and certificate table.
- `lean/TripletPareto/Certificate.lean`: kernel-checked disjoint-split inequalities.
- `lean/TripletPareto/Main.lean`: structural induction over every candidate tree and the counterexample.
- `checks/verify.py`: independent clade-based checker; all 729 disjoint-mask inequalities and all 945 binary candidate topologies.
- `lean/palomar/TripletPareto/`: independent Challenge, Solution, comparator configuration and `formalization.yaml`.

The successful build and audit are recorded in [verification.txt](verification.txt).

## Reproduce

Lean is pinned to **4.37.0-rc1**; no Mathlib dependency is needed. From this directory:

```sh
python3 checks/verify.py
cd lean
lake build
lake env lean -j1 scripts/Audit.lean
python3 scripts/check_alignment.py
```

The package sets one Lean worker per compilation to keep the finite certificate within modest memory. `decide +kernel` checks the finite computations in the kernel; the proof does not use `native_decide`, an external solver, or an assumed complete enumeration of trees. The Challenge's designated `sorry` holes are independent benchmark statements; the Solution imports only the proved library. The axiom audit covers all library declarations, including private certificate rows, and excludes the Challenge.

## Paper and formal proof

| Paper statement | Lean declaration |
| --- | --- |
| Score bounded by root contributions | `TripletPareto.fitScore_le_rawScore` |
| All disjoint split inequalities | `TripletPareto.split_certificate` |
| Bound for arbitrary valid trees | `TripletPareto.rawScore_le_upper` |
| Universal score bound 36 | `TripletPareto.fitScore_le_36` |
| Counterexample and co-Pareto failure | `TripletPareto.pareto_counterexample`, `witness_score` |
| Additional finite input claims | `input_scores`, `input_triple_counts` |

The paper follows the same finite-certificate and induction proof. Empty branches enlarge the formal candidate class; the displayed inputs and witness are ordinary binary trees. The Python enumeration is an independent cross-check and contributes no assumptions to Lean.

## Scope and remaining questions

This is a consensus-objective result, not a statistical inconsistency result under the multispecies coalescent. It leaves open quartet fit, strict-consensus/starred co-Pareto, and whether every profile has **some** unanimity-preserving optimum. Minimality in the number of taxa or inputs is not claimed. The novelty assessment and interpretation of the original conjecture require specialist review.

## Provenance

OpenAI Codex developed the example, proof, Lean code, independent checker and manuscript at the maintainer's request. No human has reviewed them line by line. Kernel verification checks the formal statements, not the literature assessment. The Palomar files are prepared for submission; this work does not claim a completed Palomar submission or review.
