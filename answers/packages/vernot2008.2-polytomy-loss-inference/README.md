# Polynomial combined-loss reconciliation at species polytomies

**Candidate full answer to `vernot2008.2` in the original unit-cost loss convention.**
The Lean library builds with the pinned toolchain, and Lean and NanoDa accepted all 16 Comparator targets.

Vernot et al. (2008) ask whether minimizing combined gene losses with a
nonbinary species tree requires the exponential subset table in their exact
algorithm. Every table can instead be represented by one integer and one
species set:

\[
\Gamma_g(F)=b_g+\mathbf1\{F\not\subseteq A_g\}.
\]

Here `F` is the incoming set of missing species, `b_g` is the empty-input
minimum, and `A_g` records the species that can be absorbed without an extra
loss. The representation is closed under both required duplications and
conditional/speciation transitions. It gives an exact minimum and one optimal
assignment in **O(nk)** set-bit operations for a component with `n` nodes and
`k` species children, with no bound on the polytomy degree.

The [paper](docs/paper.pdf) ([TeX](docs/paper.tex)) proves the compression,
constructive attainment, correspondence with the literal source recurrence,
and a complete description of every optimal local choice. Combining the
choices gives all optimal histories. A lazy iterator is provided; no
polynomial-time formula for counting all histories is claimed.

## Source convention

The result preserves the required-duplication labels and the per-edge
combined-loss model in [Vernot et al., §5.2, Algorithm 3](https://pmc.ncbi.nlm.nih.gov/articles/PMC3205801/).
Its unmemoized recurrence is explicit in the authors'
[2007 Algorithm 5.2](https://www.cs.cmu.edu/~durand/papers/vernotStolzerGD.pdf).

A nonempty set of sibling-species losses on one gene edge costs one. Moving
an absent species below a required duplication copies its loss obligation
into both children. Mandatory losses of species represented in the other
child are retained. Distinct combined groups may use different hypothetical
species resolutions, as in the source example. Optimizing one shared binary
species refinement, changing duplication labels, nonunit loss weights, and
horizontal transfer are separate problems.

The original preprocessing and component decomposition are cited background.
Lean proves the actual finite PCC assignment semantics, not an assumed
formula for its optimum. The full-tree Python wrapper implements LCA
preprocessing and fixed-loss accounting separately; it is checked code,
not extracted Lean.

## Run the algorithm

Only Python's standard library is needed. From this directory:

```sh
python3 checks/solve.py checks/example_component.json
python3 checks/solve.py checks/example_component.json --all
python3 checks/solve.py checks/example_trees.json
```

Component input gives `species_children` and a binary nested-list `component`.
Full-tree input gives `species` and `gene` as nested lists. Species nodes may
have any arity of at least two; gene nodes must be binary. A gene leaf can be
a species name or `{"gene":"copy1","species":"A"}`. Repeated species in
the gene tree are supported. Full-tree output includes the minimum, fixed
loss groups, required duplications, and an optimal assignment for every PCC. Gene edges use fixed integer IDs; leaf IDs
are reported with their gene/species labels.
The optional `--all --limit N` form streams PCC optima as JSON lines.

The interacting-loss example `((C,gamma),(D,gamma))` has mandatory losses
`D` and `C` below its root duplication. Both children already pay for one
combined group, so the missing species `B` is absorbed into `{B,D}` and
`{B,C}`. The optimum is **two**, whereas losing `B` before the duplication
would produce three groups. The same optimum holds with arbitrarily many
additional missing species.

## Lean and Palomar files

The independent [Challenge](lean/palomar/PolytomyLoss/Challenge.lean) imports
only the pure [definitions](lean/PolytomyLoss/Defs.lean). The matching
[Solution](lean/palomar/PolytomyLoss/Solution.lean) provides proofs from the
library. Sixteen public statements cover the paper's mathematical results.
Only the Challenge contains intentional proof placeholders.

| Paper statement | Lean declarations |
| --- | --- |
| Lemma 1: mandatory-loss absorption | `choice_child_value`, `chargedFree_absorb` |
| Theorem 2: exact table compression and attainment | `history_lower_bound`, `history_attains`, `summary_isLeast`, `uniform_one_surcharge`, `zero_surcharge_iff` |
| Lemma 3: literal PCC state/history preservation | `child_state_eq`, `source_history_iff` |
| Corollary 4: exact source-model optimum | `source_summary_isLeast`, `component_optimum` |
| Theorem 5: all optimal local choices | `split_choice_optimal_iff`, `split_zero_choice_iff`, `split_positive_choice_iff`, `split_paid_families_disjoint`, `dup_choice_optimal_iff` |
| Theorem 6: exact composition of optimal histories | `split_history_optimal_iff`, `dup_history_optimal_iff` |

All declarations are in namespace `PolytomyLoss`. Build inputs pin Lean and
Mathlib to `v4.37.0-rc1`; the manifest fixes the dependency commits. Runtime
bounds, parser behavior, and the published biological preprocessing theorem
are not claimed as a formal machine-cost model.

## Checks completed

```sh
python3 checks/verify.py
python3 checks/verify_optimal_choices.py
python3 lean/scripts/check_package.py
```

- **56,453** valid incoming states agree with the direct original subset recurrence.
- **933** complete-history states agree on all **1,893** optimal edge-placement outputs, with no duplicate iterator outputs in these checks.
- **176,128** local transitions agree with the complete optimal-choice characterizations.
- Eight full-tree cases include nested PCCs, skipped polytomies, species-leaf duplications, and the mapped-origin boundary.
- A **10,000-child** polytomy example is solved exactly without a subset table.
- A **4,001-node caterpillar** exercises iterative preprocessing, witness construction, and the first complete iterator output. Integer IDs and one output buffer avoid quadratic path-string or tuple copying.
- Sixteen Challenge/Solution signatures match. Static scanning finds no proof holes or added axioms in the library or Solution.

The Lake build and both axiom audits passed. The full audit checked 240 project declarations and found only standard axioms. The original manuscript describes the earlier source review. To reproduce the Lean checks:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PolytomyLoss/comparator.json
```

The submission layout and metadata are prepared for Palomar review; no
submission or acceptance is claimed. The 2019 survey by El-Mabrouk and
Noutahi still describes the exponential combined-loss algorithm. Targeted
literature checking found no later compression result, but specialist review
of novelty and the source interpretation remains pending.

## Submission bundle

[Palomar source archive](palomar-submission.zip) · [Submission guide](SUBMISSION.md) · [Archive checksum](submission.sha256)
