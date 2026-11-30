# Generic distance-split realization at arbitrary binary level

Addresses **xu2023.5**, Conjecture 9 of [Xu–Ané (2023)](https://doi.org/10.1007/s00285-022-01847-8).

## Result

For every fixed binary semidirected network topology, with positive tree-edge lengths, nonnegative hybrid lengths, and independent interior inheritance probabilities, an explicit nonzero polynomial excludes exactly the parameter equalities needed by the proof. Outside its zero set,

\[
\Sigma(d_N)=\Sigma(\operatorname{BT}_{\rm red}(N)),
\qquad \tau(d_N)=\operatorname{BT}_{\rm red}(N).
\]

Thus all splits satisfying the average-distance four-point conditions are actual cut splits. The compatibility filter in the distance split tree does nothing. Replacing degree-two blobs by effective edges preserves distances and does not increase level, giving the realization requested by Conjecture 9 **generically for every binary topology**, without a level or planarity restriction.

The result is stronger than joint genericity: **for every fixed admissible length assignment, generic inheritance probabilities suffice**. It also holds relative to the face where every hybrid edge has length zero. A pointwise companion applies when each induced quartet displays at most two topologies; a published non-outer-labelled-planar example shows this class is strictly broader than the prior planar class. A checked level-four network containing a subdivision of `K₃,₃` demonstrates genuinely nonplanar scope.

## Proof and formal scope

The [paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex) give the complete argument and prior-art discussion. [Defs.lean](lean/DistanceSplit/Defs.lean) and [Main.lean](lean/DistanceSplit/Main.lean) provide the Lean draft.

| Component | Status |
|---|---|
| All 32 five-taxon colorings and the separator invariant under B-quartet closure | Explicit Lean definitions and proof scripts; actual finite taxon sets and injections |
| Exact quartet pair sums, singleton and two-topology mixtures | Finite-sum Lean proofs |
| Deterministic error threshold and sign preservation | Lean inequalities: distance error `ε` and minimum nonzero pair-sum gap `δ > 8ε` make threshold `4ε` recover exact local labels |
| Independent switching weights, boundary point masses, polynomial evaluations, nonzero factors and finite-product exception | Lean proofs retaining the actual switching and pair-sum formulas |
| Common displayed splits equal network cut splits | Paper-only graph application of the formal separator invariant, Ané et al. (2024) Lemma 1, published B-rule completeness, and tree quartet representation |
| Generic network realization and the fixed-length strengthening | Paper applications of those results and Xu–Ané's degree-two-blob replacement |
| Nonplanar graph and known cancellation example | Independent exact Python certificates; not claimed as Lean graph proofs |

The statements in the paper's numbered Lemmas 1–9/Theorems 2 and 7 match the finite Lean statements. Network Applications A–C are explicitly designated as paper-only applications using the named graph dependencies. No desired common-split or generic-network conclusion is assumed as a Lean hypothesis.

**No Lean compilation was performed**, as requested. The scripts have been source-reviewed; no kernel acceptance, Comparator result, NanoDa result, or human review is claimed. The 24 independent Palomar Challenge/Solution targets have identical definition copies and statement headers. Only Challenge placeholders contain `sorry`.

## Checks and submission package

Run the independent checks from this directory:

```sh
python3 checks/verify.py
python3 checks/check_package.py
```

The committed reports are [verification.json](checks/verification.json) and [package_check.json](checks/package_check.json). Exact checks cover all colorings, the literal binary DAG, its `K₃,₃` subdivision, all 16 switchings, 80 positive-middle-path certificates, rational average quartet sums, and each polynomial boundary witness. They also reproduce the **published** Xu–Ané exceptional cancellation, clearly separated from the new theorem.

The package uses Lean `v4.37.0-rc1` and a pinned Mathlib manifest. Palomar files are in [lean/palomar/DistanceSplit](lean/palomar/DistanceSplit); the prepared [axiom audit](lean/scripts/Audit.lean) has not been executed. Submission metadata credits OpenAI Codex / GPT-6 Astra Pro and makes no source-author endorsement claim.

## Limits and novelty check

The earlier positive result assumes outer-labelled planarity; its Lemma 7.4 already establishes the common-split characterization on five taxa. Our separator proof extends that characterization to arbitrary taxon number. The present generic binary result allows arbitrary nonplanar blobs. It does **not** settle nonbinary networks, exceptional parameter values, or statistical sample complexity. The quartets require `O(n⁴)` arithmetic for exact classification; subsequent B-closure/tree reconstruction is an existing method.

An August 2026 SSRN abstract announces a six-taxon counterexample to the universal conjecture. Its full proof was inaccessible, so this package records it as an external claim rather than an independently verified theorem. The generic result is compatible with exceptional counterexamples. See [RESEARCH.md](RESEARCH.md) for source locations, qualifications, and the remaining work.
