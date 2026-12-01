# QDS distances do not determine maximum quartet consistency

**Question:** [`rhodes2020.8`](https://doi.org/10.1109/TCBB.2019.2917204), comparing Quartet Distance Supertree with maximum quartet consistency.

**Status: Partial.** The explicit results below are **Claimed**, supported by complete mathematical arguments, exact graph checks, and a source-reviewed Lean draft. The broader statistical and empirical comparison remains open. Lean compilation and kernel verification have not been run.

## Results

QDS retains only pairwise quartet-separation counts before fitting a tree. We prove that this loses information needed to maximize quartet agreement, independently of the chosen distance method.

- **Complete five-taxon characterization.** Exactly six complete unweighted quartet inputs give the constant off-diagonal QDS distance ten. Each has MQC optimum two. Every output tree scores one on two of these inputs and two on the other four.
- **Sharp decision bounds on that fiber.** Every deterministic matrix-only decoder has worst-case approximation ratio `1/2`. The best randomized worst-case expected ratio is exactly `5/6`, and its best worst-case probability of finding an optimum is exactly `2/3`. Uniformly choosing among the fifteen binary trees attains both randomized values. Five taxa is the first possible obstruction for complete input.
- **Arbitrarily many taxa with sparse input.** On `k` disjoint blocks, the actual full QDS matrix is constant across all profile choices, MQC optimum is `2k`, every deterministic decoder has an input with score `k`, and every randomized decoder has an input with expected score at most `5k/3`. This extension uses only the five local quartets per block; it is explicitly a sparse-input result.
- **Different unique optima on complete input.** Two complete unweighted six-taxon inputs have exactly the same QDS matrix, but different unique MQC maximizers, each scoring `9/15`. Every tree scores at most eight on one input. Thus tied MQC solutions do not explain the information loss.
- **Universal local trade.** Replacing `ac|be, ae|cd, bc|de` with `ae|bc, ac|de, be|cd` preserves every pairwise separation count, in any ambient taxon set and with any shared background input.

These statements compare the information needed for exact MQC optimization. They do not assert that MQC is statistically more accurate under a biological model or that QDS is inconsistent.

## Deliverables

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Paper-to-Lean map](docs/proof-map.md).
- [Proof source](lean/QDSInformation/Main.lean) and shared [definitions](lean/QDSInformation/Defs.lean).
- [Palomar Challenge](lean/palomar/QDSInformation/Challenge.lean), [Solution](lean/palomar/QDSInformation/Solution.lean), [Comparator configuration](lean/palomar/QDSInformation/comparator.json), and [metadata](lean/palomar/QDSInformation/formalization.yaml).
- [Independent exact checker](checks/verify.py) and [verification record](VERIFICATION.md).
- [Source and prior-work audit](SOURCES.md), [remaining work](RESEARCH.md), and [submission instructions](SUBMISSION.md).
- [Submission bundle](submission.zip) with [file hashes](MANIFEST.json).

## Verification and formal scope

The independent checker constructs actual adjacency-graph trees by exhaustive leaf insertion and extracts quartets using graph distances. It verifies all **243** complete five-taxon inputs, all **15** five-taxon trees and **105** six-taxon trees, the exact five-input fiber, both unique six-taxon optima, and the equivalence of all **1,440** six-taxon shape/permutation encodings with the graph topology set.

The formal five-taxon trees are represented by their two disjoint cherries; formal six-taxon trees use the two possible internal shapes (star or path) and all leaf permutations. These are intrinsic representations of all small trees, not a list of alleged optimum candidates. Their elementary graph interpretation is explained in the paper and independently verified for every topology. The sparse theorem uses the product of score-relevant block restrictions; arbitrary tuples are realized by attaching the block trees to a backbone. General graph isomorphism and that graph gluing operation are not separately formalized.

All **37** Challenge/Solution statements match exactly. Challenge definitions are copied verbatim and import only Mathlib. The proof library and Solution contain no `sorry`, `admit`, custom axioms, or `native_decide`. Finite certificates use ordinary `decide`; symbolic and decision-theoretic arguments use ordinary Lean proofs.

**Lean elaboration, compilation, axiom audit, Comparator and NanoDa remain pending.** “Source-reviewed” does not mean kernel-verified. Palomar submission and acceptance are not claimed.

```sh
python checks/verify.py
python checks/source_audit.py
python lean/scripts/sync_challenge_defs.py --check
```

For later formal verification, Lean and Mathlib are pinned to `v4.37.0-rc1`:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/QDSInformation/comparator.json
```

## Novelty boundary

The targeted literature audit found the published QDS definition and consistency results, weighted metric-quartet reconstruction, and quartet graph constructions, but no matching constant-summary MQC-decision obstruction. This is a search conclusion, not a guarantee of historical priority. The existing repository work on confidence-weighted QDS and normalized weighted quartet fit studies different observation maps and does not prove these results. Details and primary URLs are in [SOURCES.md](SOURCES.md).

## Credits

The-Anh Vu-Le directed the task. OpenAI Codex (GPT-6 Astra Pro), with parallel research and review agents, developed the examples, arguments, Lean draft, exact checker, manuscript and submission sources. No human review is asserted. Apache-2.0, following the repository license.
