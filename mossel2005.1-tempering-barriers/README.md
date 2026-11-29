# Fixed heating leaves an exponential barrier in phylogenetic MC3

**Question:** `mossel2005.1`, repeated as `mossel2006.4`. Does Metropolis coupling overcome the two-tree-mixture bottleneck?

**Result:** every fixed finite ladder of positive inverse temperatures still has exponential **cold-coordinate** worst-initialization mixing time on the published Mossel–Vigoda mixture event. The theorem permits continuous branch lengths, arbitrary within-topology parameter updates, correctly accepted coordinate permutations, and NNI/SPR/TBR topology proposals. The full question remains **partial** because ladders approaching inverse temperature zero and larger topology proposals are not settled.

[Draft paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Lean library](lean/TemperingBarriers/Main.lean) · [Palomar package](lean/palomar/TemperingBarriers)

## What is proved

Let `A` be the peak with cold mass at most `1/2`, and `C` the intermediate topologies. Suppose each heated joint-state target satisfies

`νᵢ(C) ≤ K exp(−βᵢ G) νᵢ(A)`.

With `k` replicas and `βᵢ ≥ b`, initializing the stationary product law conditionally on every replica lying in `A` gives

`P(cold_t ∈ A | all replicas start in A) − ν_cold(A) ≥ 1/2 − t k K exp(−b G)`.

This event discrepancy lower-bounds cold total variation. A swap cannot leave the all-`A` event. A local exit must place exactly one replica in `C` while the others remain in `A`. Product probabilities therefore cancel the potentially tiny initialization mass, leaving a sum of individual mass ratios. No equal-peak-mass assumption is used.

The ratio estimate is obtained from the **joint tempered density** `exp(β log L) qβ`, using `qβ = prior` for likelihood-only heating or `qβ = prior^β` for posterior-density heating. It never replaces an integral of a powered likelihood by a power of an integrated likelihood.

Before this initialization can be within `1/4` in cold total variation, necessarily

`b G ≤ log(4 t k K)`.

Mossel–Vigoda's published uniform likelihood gap has `G = 0.1 a log(1/a) N`. For fixed positive temperatures and a fixed regular prior with finite powered integrals, `K` is independent of the number of sites `N`, giving the exponential lower bound. On finite-volume parameter domains with a regular normalized prior, the prior-power envelope supplies a uniform `K` even for changing temperatures. Then polynomial transition budgets require `b = O(log N / N)`; for a fixed-increment ladder, polynomially bounded resources require `k = Ω(N / log N)`. These are necessary conditions, not mixing guarantees.

## Formal and research scope

All new numbered results use the same definitions and proofs in the paper and the Lean draft. The formal probability space is an arbitrary measurable trajectory space and the targets are actual product measures. It therefore allows continuous branch coordinates. The formalization does not substitute a finite-state likelihood surrogate.

The following are explicit cited background inputs, not custom Lean axioms:

- **The published phylogenetic likelihood gap and its high-probability sampling event**, Mossel–Vigoda (2006), Lemma 20. These are not reproved here. The new integral theorem is conditional on the stated uniform log-likelihood bounds.
- **Invariance of correctly accepted Metropolis local and swap kernels** for their product target. The main theorem explicitly assumes the corresponding stationary trajectory marginals and allowed transition support.
- **Five-leaf SPR/TBR graph interpretation.** Lean checks all fifteen encodings and the peak nonadjacency. The raw vertex-edge graph correspondence is explained in the manuscript and independently checked in Python, rather than claimed as a new Lean graph theorem.

The source theorem is applied to both possible peak patches; this permits choosing the smaller cold peak after observing the data. Fixed finite ladders need no uniform-in-temperature prior bound, only finite prior-power integrals at the selected temperatures. The changing-temperature resource interpretation requires control of their prefactor `K` as stated.

**Remaining:** tuned ladders tending to zero, positive mixing upper bounds, typical-initialization guarantees, and proposals directly connecting peak topologies. No failure claim is made for every finite data set or every initialization.

## Paper–Lean map

| Paper | Lean declarations |
|---|---|
| Lemma 2.1 | `permutation_preserves_allIn`, `replica_exit` |
| Lemma 2.2 | `allIn_mass`, `exitLayer_mass_bound`, `choose_cold_peak` |
| Lemma 2.3 | `trajectory_escape`, `conditional_survival` |
| Theorem 2.4 | `coupled_cold_bias` |
| Lemma 3.1 | `integrated_tempering_gap`, `normalization_preserves_gap` |
| Lemma 3.2 | `prior_power_envelope`, `prior_power_integrals` |
| Theorem 3.3 | `sum_temperature_bound`, `coupled_cold_bias_exponential` |
| Corollary 3.4 | `temperature_resource_bound` |
| Lemma 4.1 | `fifteen_distinct_encodings`, `peaks_not_adjacent`, `topology_exit` |

There are **18 independently restated Palomar targets**. Challenge definitions are copied verbatim from the theorem-free definitions module. The Solution imports the proof library and restates the same signatures.

## Verification status

**Agent-reviewed and mechanically source-audited Lean draft; not compiled.** This follows the requested no-compilation workflow. Source checks verify definition/signature identity and absence of proof admissions or custom axioms. Lean elaboration, kernel/axiom checks, NanoDa and Comparator execution remain pending. The intentional Challenge holes are the specifications, not proved-library admissions.

The independent exact checker validates all fifteen topology encodings against actual SPR moves, NNI inclusion, peak nonadjacency, and rational MC3 kernels with and without within-topology hidden states. It checks row sums, detailed balance, exit-layer mass cancellation and cold-event bounds. Its rational targets are supplementary tests of the probability argument, not optimized phylogenetic likelihoods. The [audit record](docs/source-audit.md) lists inspected APIs, executed checks, and the remaining kernel checks.

```sh
python checks/verify.py
python lean/scripts/sync_submission.py --check
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Lean and Mathlib are pinned to `v4.37.0-rc1`, following the requested reference layout. Future verification commands, deliberately not run for this draft:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/TemperingBarriers/comparator.json
```

The Palomar project path is `mossel2005.1-tempering-barriers/lean`. The standalone Challenge, Solution, comparator configuration and v0.4 metadata are included. No external registration, acceptance or source-author endorsement is claimed.

## Prioritization and credit

This 2005 question offers a concrete theoretical failure guarantee for a widely used inference strategy. It was selected after excluding existing likelihood and covarion packages and checking later tempering literature. General tempering bottlenecks are prior work; the paper credits Woodard, Schmidler and Huber (2009). The asserted contribution is this explicit phylogenetic fixed-ladder application, its cold-marginal bound, and the matching formal draft, not the first discovery that tempering can mix slowly. Historical novelty has not been independently certified.

The-Anh Vu-Le directed the research. OpenAI Codex prepared the argument, formal draft, manuscript and checks. See [research notes](docs/research-notes.md) for discarded routes and exact outstanding obligations.

License: Apache-2.0, as in the repository root.
