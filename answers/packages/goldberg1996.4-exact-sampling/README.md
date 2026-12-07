# Exact random generation under phylogenetic-number constraints

Goldberg et al. ask how to generate phylogenies at random subject to constraints on how many connected components any character state occupies. The finite ensembles here put constraints on the sampled labelled history. The source also defines the phylogenetic number of an input as the minimum over its possible histories. [Goldberg et al., pp. 114 and 135](https://doi.org/10.1016/S0166-218X(96)00060-1).

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact synthetic checks and reference samplers](checks/check.py)
- [Lean proofs](lean/PhyloSampling/Main.lean) and [Palomar metadata](lean/palomar/PhyloSampling/formalization.yaml)
- [Standalone archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

The manuscript gives uniform sampling of free labelled topology with specified profiles, of assignments on a specified rooted tree, and of topology and profiles with a fixed number of labelled ancestral slots on the complete permissible graph. It also derives the independent binomial component law for one character under a uniform labelled tree.

Run `python3 -B checks/check.py`. The reference code uses vertex 0 as the root. `exact_sample` draws a topology for fixed vertex profiles, and `exact_assignment_sample` draws the states of one character on a given rooted topology. Both use caps and optional exact counts or maximum constraints. Empty feasible ensembles return `None`. The joint free-topology and ancestral-profile algorithm and fixed-tree sampling across multiple characters are described in the manuscript.

Lean proves the state component count, disjoint partition by parent choice, and telescoping product of exact completion ratios. The determinant and its truncation, fixed-tree recurrence, profile-histogram sampling, and Cayley-tree law have manuscript proofs. From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. The Comparator configuration is `palomar/PhyloSampling/comparator.json`.

Leslie Ann Goldberg, Paul W. Goldberg, Cynthia A. Phillips, Elizabeth Sweedyk and Tandy Warnow posed the question. The-Anh Vu-Le directed the work.
