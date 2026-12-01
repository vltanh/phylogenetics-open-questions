# Partial — exact coalescent likelihood on compact ancestral configurations

**Question:** `wu2016.1`, Full likelihood and Bayesian inference: compute exact
multispecies-coalescent gene-tree probabilities efficiently with many populations.

This draft gives an **exact weighting for the compact ancestral configurations
(CACs) already introduced by STELLS2**. It provides an exact algorithm on arbitrary
binary gene/species tree pairs, with a polynomial bound on a broad structural
class that includes genuinely discordant trees of unbounded size. The unrestricted
polynomial-time or hardness question remains open.

The package includes a [draft paper](docs/paper.pdf), [LaTeX source](docs/paper.tex),
an [exact rational implementation](algorithm.py), independently checked examples,
and a [Lean/Palomar project](lean). **The Lean proofs were reviewed as source;
they were not compiled. No kernel or Comparator verification is claimed.**

## What changes

For population `b`, partition its sampled genes into the maximal clades of the
fixed gene tree contained in that population. A CAC records their remaining
lineage counts `r = (r₁,…,rₖ)`. STELLS2 stores an approximate probability on these
states because ordinary fine configurations with the same counts can have
different transition probabilities.

We instead store

\[
M_b(r)=\sum_{F:\,c(F)=r}\Pr(F)\prod_i H(F_i),
\]

where `H(Fᵢ)` counts all compatible ways to finish the remaining coalescences of
component `i`. Partitioning completions by their first event shows that the
weighted sum of all compatible one-event successors is exactly `H(Fᵢ)`.
Consequently, each component decrement has unit weighted transfer. At a species
join, assembling two residual components of sizes `a,b` multiplies their weights
by `binom(a+b−2,a−1)`. The initial seed weights and these join factors are essential.
At the completed root the weight is one, so the final result is the ordinary
likelihood.

These tables are weighted masses, not probabilities of the CAC events. The
branch calculation retains the full Kingman rate `binom(R,2)`; incompatible
coalescences lose probability mass rather than being renormalized away.

## Structural bound and a new tractable class

Let `n` be the number of sampled gene leaves, `m` the number of species-tree
populations (including ancestral populations), and

\[
V_b=\prod_{C\in\mathcal C_b}|C|,\qquad V=\max_bV_b.
\]

The number of possible count states is exactly `V_b`. The algorithm uses
`O(m n V² + m n³)` arithmetic operations and `O(m V + n²)` numeric storage, with
polynomial tree bookkeeping. If at most `a` nonsingleton components occur at any
population, then `V ≤ nᵃ`, giving `O(m n^(2a+1) + m n³)` arithmetic work.
Singleton components add no state dimension. This is an **XP bound in `a`**,
not an FPT claim or a bit-complexity claim.

Already `a=1` permits arbitrarily many discordant modules: use a common backbone,
replace each leaf in the species tree by `((aᵢ,bᵢ),cᵢ)` and in the gene tree by
`((aᵢ,cᵢ),bᵢ)`. The discordant cherry has two singleton components; whole modules
and backbone populations have a single component. Thus exact evaluation is
`O(m n³)` even with an unbounded number of disagreeing clades and populations.
The known monophyletically concordant class is also included.

## Precise proof and formalization boundary

The main paper theorem and Lean theorem use the **same annotated-program input**:
residual binary-tree forests, finite branch-history transfers, independent
species joins, and explicit plans of adjacent swaps and glues. The whole-program
induction proves fine-history evaluation equals compressed evaluation. It does
not assume the local compression theorem: the residual-tree identity, branch
identity, and assembly identities are proved in the draft.

| Paper | Lean statement |
|---|---|
| Theorem 1 | `Shape.next_size`, `Shape.hist_next` |
| Theorem 2 | `finite_history_transfer` |
| Theorem 3 | `branch_transfer` |
| Theorem 4 | `counts_assemble`, `assembly_weight` |
| Theorem 5 | `exact_compression` |
| Corollary 6 | `likelihood_exact` |
| Proposition 7 | `state_count`, `volume_le_active_power` |
| Proposition 8 | `history_weight_unique` |

The paper also gives full hand arguments constructing these annotations from
labelled gene/species trees and connecting branch weights to the Kingman process.
That compiler, the stochastic interpretation, the multinomial closed form, the
implementation's loop count, and Python-to-Lean refinement are **outside the Lean
formalization**. They are not hidden assumptions in a purported raw-tree theorem.
The solution sources contain no intended `sorry`, `admit`, or custom axioms;
Challenge files deliberately leave 11 statements as proof tasks. Compilation,
axiom auditing, Comparator, NanoDa, and human review remain pending.

## Verification performed

[Exact-check results](checks/results.json):

- **11,425** exact probability comparisons with an independent ordinary
  ancestral-configuration enumerator, including every gene/species pair through
  five leaves and nonmonophyletic multi-allele examples.
- **124** full-distribution normalization checks.
- **63,936** assembly-state checks comparing coarse-skeleton factors with the
  explicit adjacent swap/glue annotations used in the formal model.
- **312** scalar branch checks comparing the quadratic table recurrence with
  its independent partial-fraction formula, including zero-duration and infinite
  branch limits.
- Source review of the proofs by separate agents, exact definition synchronization,
  and identical Challenge/Solution statement headers. These are source checks,
  not successful Lean builds.

The oracle retains actual gene-node sets and enumerates every compatible pair
merger. It never uses component history weights or CAC compression. The scalar
branch formula is shared with the oracle and is checked separately.

## Reproduce

```sh
python algorithm.py example.json
python checks/verify.py
python checks/check_package.py
python lean/scripts/sync_challenge_defs.py --check
python checks/package_submission.py
```

The example is the discordant triple `G=((A,C),B)` on `S=((A,B),C)` with
`exp(−t_AB)=1/2`; it returns exactly **1/6**. Input branch survivals are rationals
in `[0,1]`; one is a zero-duration branch, zero is its infinite-duration limit,
and the root population always has infinite duration. Multiple genes per species
are supported through `gene_species`. This is an exact reference implementation,
not a claimed production-scale benchmark.

Commands for a future kernel validation, **not run for this draft**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/Fragmentation/comparator.json
```

Lean/Mathlib are pinned to `v4.37.0-rc1`, following the requested reference layout.
The [Palomar directory](lean/palomar/Fragmentation) contains the Challenge,
Solution, Comparator configuration and metadata. The submission project path is
`wu2016.1-fragmentation-width/lean`. The [submission archive](palomar-submission.zip) contains this project;
[SHA256SUMS](SHA256SUMS) records its checksum. It has been packaged, not submitted.
After source or PDF changes, rerun `python checks/package_submission.py` to
refresh the deterministic archive and checksums. The included license makes the
source archive self-contained.

## Prior work and novelty audit

The [audit record](RESEARCH_NOTES.md) gives the sources, searches and scope decisions.
The closest papers are:

- [Wu 2016, CompactCH](https://doi.org/10.1093/bioinformatics/btw261): exact
  polynomial work for a fixed number of populations.
- [Pei and Wu 2017, STELLS2](https://doi.org/10.1093/bioinformatics/btx079),
  Sections 3.1–3.3: introduces the CAC vectors used here and approximates their
  coefficients. **The vector representation is credited to this paper.**
- [Truszkowski, Scornavacca and Pardi 2021](https://doi.org/10.1016/j.tpb.2020.12.002):
  already solves monophyletically concordant gene-tree probabilities exactly in
  polynomial time. That subclass is not a new result of this package.
- [Yu and Nakhleh 2013](https://doi.org/10.1186/1471-2105-14-S15-S6): its weighted
  ancestral configurations retain lineage identity; they differ from the
  completion-history weighting before CAC compression here.

The repository audit found no earlier attempt at `wu2016.1` or the same exact
CAC-weighting problem under related question IDs. Literature searches found
partial prior answers but no existing exact weighted-CAC result. Priority still
requires external review.

## Remaining question

Large active width can still make the state volume exponential. This package
does not establish a polynomial bound for unrestricted input, a hardness theorem,
full sequence likelihood, or an efficient search over species trees. Those are
separate remaining tasks.

The-Anh Vu-Le directed the work. OpenAI Codex agents developed the mathematics,
implementation and Lean draft. No external authors were contacted.
Apache-2.0, as in the included [license](LICENSE).
