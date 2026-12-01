# A linear root test for the six-taxon species tree with three cherries

**Verified research draft:** all six Lean modules compile, the 31-declaration
axiom audit passes, and the clean, sandboxed Palomar comparator accepts all
eleven submitted theorems with both the Lean and `nanoda` kernels. The
independent symbolic calculation also passes. See
[checks/VERIFICATION.md](checks/VERIFICATION.md) for the verified source commit
and successful CI job. The package has not been submitted to Palomar.

This directory addresses catalogue question `allman2018-splits.3`: the remaining
six-taxon root exception in Allman, Degnan and Rhodes,
[*Split probabilities and species tree inference under the multispecies coalescent model*](https://doi.org/10.1007/s11538-017-0363-5).
Their generic rooted-topology theorem leaves three possible root placements when
there are three known two-taxon clades. The proposed result separates all three
placements with linear scores, for every positive finite resolving-edge length.
It also permits zero cherry-stem lengths.

## Result

Let the three cherries be `A = ab`, `B = cd`, and `C = ef`. Write `p_D` for the
probability of the unrooted gene-tree split `D | complement(D)`. Only nine split
marginals are needed:

| Coordinate | A | B | C |
| --- | --- | --- | --- |
| q | p_ab | p_cd | p_ef |
| t | p_acd | p_abc | p_abe |
| r | p_ce | p_ae | p_ac |

Compute `s_i = -q_i - 2 t_i + 2 r_i`. The cherry adjacent to the species-tree
root has the strictly largest score. The other numerical parameters need not
be known or estimated.

For the canonical tree `(((a,b):t_x,(c,d):t_y):t_w,(e,f):t_z)`, put
`x = exp(-t_x)`, and similarly for `y`, `z`, `w`. On
`0 < x,y,z ≤ 1` and `0 < w < 1`, both winning score differences are at least

`gamma = (1/3) w z (1 - w^2) (x + y) > 0`.

Each score changes by at most five times a uniform error bound on the nine
coordinates. Consequently, `10 epsilon < gamma` guarantees the correct empirical
winner. Conversely, an observed gap above `10 epsilon` certifies its winner if
the supplied coordinate-error bound is valid. At the unresolved central root,
`w = 1`, all scores tie.

The paper is [docs/paper.pdf](docs/paper.pdf), with source
[docs/paper.tex](docs/paper.tex). The claim about arbitrary numbers of taxa is a
consequence of the published reduction and this exceptional-family theorem;
the old reduction is not re-formalized here. No branch-length identifiability or
accuracy guarantee for gene trees inferred from finite sequences is claimed.

## Formal model and proof

[lean/SixTaxonRoot/Defs.lean](lean/SixTaxonRoot/Defs.lean) defines a finite Kingman
experiment from lineage masks and pair-merger choices. It sums over the eight
outcomes on the three cherry stems, uses the pure-death transition law on the
four-taxon ancestral population, and counts successful histories. At the root,
the exact two-color recurrence compresses histories; a persistent flag retains
splits that formed before a later merger. No split-probability formula or
identifiability assertion appears as a hypothesis.

The proof evaluates nine rational history-count tables by ordinary Lean kernel
reduction, expands the nine split polynomials, factors the score differences,
and proves their signs. Cyclic relabelling covers every root placement. The
formal model is the finite experiment described in the paper; the standard
connection with the general continuous-time MSC is background.

| Paper result | Principal Lean declarations |
| --- | --- |
| Root classification | `root_score_unique`, `rooted_data_unique`, `root_identifiable` |
| Exact score gaps | `score_gap_left`, `score_gap_right` |
| Quantitative separation | `root_score_margin`, `central_root_tie` |
| Error certificates | `dataScore_lipschitz`, `root_score_robust`, `empirical_winner_certified` |
| Boundary equality for the margin | `margin_sharp_at_boundary` |

## Build and verification

Lean and Mathlib are pinned at `v4.37.0-rc1`. From this directory:

```sh
cd lean
lake exe cache get
lake build
python scripts/sync_challenge_defs.py --check
python scripts/check_axioms.py
bash scripts/compare_clean.sh
```

The comparator requires Linux, bubblewrap, and the pinned toolchain
with `nanoda_bin` available. The clean comparison passed in
[GitHub Actions](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46270526954/job/141370186299)
with its normal sandbox enabled.

The source and solution contain no `sorry`, custom axioms or `native_decide`.
The independent Challenge intentionally has statement placeholders; it imports
only Mathlib modules and copies the definitions verbatim. The Solution imports
the proof library and proves exactly the same theorem types. The synchronization
check detects changes to either definitions or statements.

Rebuild the paper with `latexmk -pdf paper.tex` from `docs/`. The files under
`checks/` provide independent symbolic reproduction and the score estimator;
they are supplementary checks, not dependencies of the Lean proof.

## Palomar package

Use project path `allman2018-splits.3-six-taxon-root/lean` and these files:

- `palomar/SixTaxonRoot/Challenge.lean`
- `palomar/SixTaxonRoot/Solution.lean`
- `palomar/SixTaxonRoot/comparator.json`
- `palomar/SixTaxonRoot/formalization.yaml`

All eleven exported theorem types are compared. The audit checks those eleven
library theorems, the eleven corresponding Solution declarations and the nine
history-count table theorems. It rejects every axiom outside `propext`,
`Quot.sound` and `Classical.choice`. The current successful audit output is
[checks/lean-axioms.txt](checks/lean-axioms.txt).

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex, using GPT-6 Astra Pro and parallel
agents, derived and independently checked the result, wrote the Lean source,
and prepared the manuscript and package. No human mathematical review or
endorsement by the original authors is claimed. Apache-2.0; see the repository
[LICENSE](../../docs/LICENSE).
