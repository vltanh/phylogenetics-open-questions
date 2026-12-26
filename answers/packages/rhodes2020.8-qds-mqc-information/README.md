# QDS distances do not determine maximum quartet consistency

**Question:** [`rhodes2020.8`](https://doi.org/10.1109/TCBB.2019.2917204), comparing Quartet Distance Supertree with maximum quartet consistency.

**Partial result.** Lean verifies the finite score bounds. The broader statistical and empirical comparison remains open.

## Results

QDS retains only pairwise quartet-separation counts before fitting a tree. We prove that this loses information needed to maximize quartet agreement, independently of the chosen distance method.

- **Complete five-taxon characterization.** Exactly six complete unweighted quartet inputs give the constant off-diagonal QDS distance ten. Each has MQC optimum two. Every output tree scores one on two of these inputs and two on the other four.
- **Sharp decision bounds on that fiber.** Every deterministic matrix-only decoder has worst-case approximation ratio `1/2`. The best randomized worst-case expected ratio is exactly `5/6`, and its best worst-case probability of finding an optimum is exactly `2/3`. Uniformly choosing among the fifteen binary trees attains both randomized values. Five taxa is the first possible obstruction for complete input.
- **Arbitrarily many taxa with sparse input.** On `k` disjoint blocks, the actual full QDS matrix is constant across all profile choices, MQC optimum is `2k`, every deterministic decoder has an input with score `k`, and every randomized decoder has an input with expected score at most `5k/3`. This extension uses only the five local quartets per block; it is explicitly a sparse-input result.
- **Different unique optima on complete input.** Two complete unweighted six-taxon inputs have exactly the same QDS matrix, but different unique MQC maximizers, each scoring `9/15`. Every tree scores at most eight on one input. For this pair, either optimizer scores eight on the other input. A fair choice between them achieves the best possible worst-case expected score of 8.5, a ratio of 17/18.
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

The five-taxon codes specify disjoint cherries. The six-taxon codes specify an internal shape and a leaf permutation. Distinct codes can describe the same tree, so uniqueness concerns the displayed quartet signature. The sparse proof works on tuples of restrictions. The paper gives the graph construction that realizes a tuple.

The library and Solution compile. Their axiom dependencies are limited to `propext`, `Classical.choice` and `Quot.sound`. The independent Challenge contains statement placeholders. Local Comparator accepted the Solution against the Challenge with Lean, NanoDa and verified Con-Ron.

```sh
python checks/verify.py
python checks/source_audit.py
python lean/scripts/sync_challenge_defs.py --check
```

The project pins Lean and Mathlib to `v4.37.0-rc1`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/QDSInformation/comparator.json
```

## Novelty boundary

The targeted literature audit found the published QDS definition and consistency results, weighted metric-quartet reconstruction, and quartet graph constructions, but no matching constant-summary MQC-decision obstruction. This is a search conclusion, not a guarantee of historical priority. The existing repository work on confidence-weighted QDS and normalized weighted quartet fit studies different observation maps and does not prove these results. Details and primary URLs are in [SOURCES.md](SOURCES.md).

## Credits

The-Anh Vu-Le directed the task. OpenAI Codex (GPT-6 Astra Pro), with parallel research and review agents, developed the examples, arguments, Lean proofs, exact checker, manuscript and submission sources. No human review is asserted. Apache-2.0, following the repository license.
