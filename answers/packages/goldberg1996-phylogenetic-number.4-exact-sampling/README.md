# Exact random generation under phylogenetic-number constraints

[Paper PDF](docs/paper.pdf) · [TeX source](docs/paper.tex) ·
[Lean draft](lean/PhyloSampling/Main.lean) ·
[Standalone Palomar metadata](lean/palomar/PhyloSampling/formalization.yaml)

Goldberg et al. ask how to generate phylogenies at random with constraints on
the maximum number of connected components of any character state.
[Original source, §7, pp. 135–136](https://doi.org/10.1016/S0166-218X(96)00060-1)

The draft gives exact uniform samplers for two ensembles. With known vertex
profiles, a truncated matrix-tree polynomial counts completions and allows
sampling free tree topology. With topology given, a bottom-up polynomial
recurrence counts label assignments and samples them uniformly, including
partially prescribed profiles. The methods allow upper or exact component
counts. By combining profile histograms and conditional tree sampling there
is also a joint sampler with free topology and a fixed profile alphabet.
The counted number is the number of the sampled history. Determining the
minimum for its leaf matrix is a different optimization problem.

The single-character formula gives independent binomial component counts
minus one under a uniform labelled tree. The Python check uses the
division-free determinant recursion, compares counts with brute force and
samples valid completions.

    python3 checks/check.py

The Lean draft and standalone Palomar project state the entry-count identity,
matrix-tree polynomial, conditioning partition, and single-character formula.
The ring truncation, label dynamic program and complexity bounds appear in the
manuscript. Four explicit Lean proof obligations remain. Lean and Comparator
compilation are deferred.

Leslie Ann Goldberg, Paul W. Goldberg, Cynthia A. Phillips, Elizabeth
Sweedyk and Tandy Warnow posed the original question. OpenAI Codex authored
the draft and checks under vltanh’s direction.
