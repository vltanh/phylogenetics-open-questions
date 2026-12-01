# lafond2019.3 · Quartet consensus with an unresolved-output penalty

For every fixed rational penalty $p>0$, deciding whether a multifurcating unrooted tree attains a given total quartet loss is NP-complete, even when every input is a binary tree on the same leaves. Each input votes on every four-set. Agreement costs zero, a conflicting resolution costs one, and an unresolved output costs $p$. At $p=0$ the star scores zero. The decision problem remains NP-complete when the rational penalty is supplied with the instance.

For $p\geq 1/2$, the reduction preserves the number of input rankings. Three input trees suffice by the three-voter Kemeny hardness theorem. With two input trees either input attains the minimum, so three is sharp. For $0<p<1/2$, the reduction uses a polynomial number of input trees. It also proves hardness of aggregating strict rankings into a weak order at that penalty.

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean reduction](EndToEnd.lean) · [Independent checker](verify.py)

## Source and related work

Lafond and Scornavacca posed the general-penalty question in the conclusion of their 2017 paper. They had established hardness for binary-output Weighted Quartet Consensus and observed that their reduction also covers high unresolved penalties. Bansal, Dong and Fernández-Baca had proved that binary inputs admit a binary median whenever $p\geq 2/3$. The later WQC approximation scheme applies to its binary-output agreement objective. [Original question](https://doi.org/10.4230/LIPIcs.CPM.2017.28) · [Parametric quartet distance](https://doi.org/10.1016/j.tcs.2011.08.027) · [Journal article](https://doi.org/10.1016/j.tcs.2018.10.005)

Kemeny hardness for four strict ballots is due to Dwork et al. Peters and Madarasi give three-voter hardness. McGarvey's two-ballot construction supplies signed margins on a polynomially enlarged set of ranking items. [Four-voter theorem](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/rank_www10.html) · [Peters](https://arxiv.org/abs/2607.25540) · [Madarasi](https://arxiv.org/abs/2607.28588) · [McGarvey](https://doi.org/10.2307/1907926)

## What Lean checks

All declarations below use the `QuartetPenalty` namespace or the indicated nested namespace. Ranks take integer values and allow ties. The source ranges over permutations of `Fin n`. Every input of the tree reduction has a genuine display on every four-set.

| Paper claim | Lean statement and hypotheses |
| --- | --- |
| Low-penalty Kemeny-to-tree reduction | `low_kemeny_tree` takes any finite strict ballot profile, a natural threshold $K$, and a rational $0<p<1/2$. It uses the computed multiplicity, clone count and anchor size. It proves every resulting input tree is binary and that a source permutation with at most $K$ mistakes exists iff a laminar output on the constructed taxon set has full quartet score at most the computed tree threshold. |
| High-penalty Kemeny-to-tree reduction | `high_kemeny_tree` takes the same profile and threshold, with $1\leq 2p$, and proves the same conclusions with exactly one completely resolved input tree per source ballot. |
| Projection of arbitrary trees | `AnchorTree.path_projection` applies to every laminar family, including multifurcating outputs. `slice_lower_strict` constructs one of two strict completions at $2p\geq1$. `AnchorTree.caterpillar_outcome` realizes all weak-order comparisons, including a star at tied ranks. |
| Tree representation and binary inputs | In `AnchorTree`, `unique_parent`, `reaches_root`, `descendants`, `labels_are_leaves`, `internal_branches` and `completed_display` prove the parent-edge construction and preservation of quartet displays. `FiniteAnchors.ballot_binary` proves every four-set of a strictly ranked input is resolved. The paper uses the standard equivalence of fully resolved unrooted trees and trivalent trees, and obtains a laminar family by rooting a given tree. |
| All four-sets and explicit amplification | `TreeTransfer.key_index`, `full_lower` and `full_upper` handle the full score. `FiniteAnchors.weak_concrete` and `strict_concrete` give the threshold iff for strict input ballots, a specified positive rank-score gap and an automatically sized pair of pendant ends. `EndToEnd.lean` supplies the gaps at the concrete thresholds. |
| All physical weak outputs below one half | `lump_clones`, `menu_lower`, `grouped_normalize` and `physical_threshold` permit arbitrary ranks on the individual clones. `strict_to_weak` chooses the constants from the profile and proves the calibrated strict-to-weak threshold iff. |
| Actual ballots and scores | `calibrated_margin` computes the margins of explicit pairs of strict ballots. `physical_score_eq` identifies their total on all physical pairs with twice the normalized price. `indexed_score` reindexes actual voters and physical pairs to the ordinary `rankScore`. `voters_exact` proves there are exactly $4F$ ballots. |
| Zero penalty and two input trees | `zero_star` proves the zero score and lower bound at $p=0$. `two_input_optimal` proves the two-input pointwise optimum after summing over all four-sets for $2p\geq1$. |

The published NP-hardness of strict Kemeny is an external source theorem. The manuscript proves polynomial size, NP membership, and the optional modification making all input topologies distinct. Lean verifies the finite mathematical reductions. Its statements do not formalize machine models or complexity classes.

## Reproduce

The project pins Lean and Mathlib to `v4.37.0-rc1`. From this directory run the following commands.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 verify.py
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The dependency-free checker enumerates every weak ranking on six types in four two-candidate instances (18,732 rankings), enumerates all labelled unrooted phylogenies in three test panels (3,014 trees), and tests seven penalties from zero to $3/2$. It computes quartet restrictions from edge splits, works with exact fractions, and checks the grouped-price identity on independently materialized lists of clone-expanded strict ballots. The three- and four-candidate menu instances test every gap, every occupied position and every source permutation.
