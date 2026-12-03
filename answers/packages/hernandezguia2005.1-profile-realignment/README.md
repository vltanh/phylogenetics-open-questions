# Reversible profile realignment for multiple-alignment annealing

This draft answers `hernandezguia2005.1`. It mixes the source’s short lattice moves with a large move that realigns two row groups while keeping their internal alignments fixed. The profile proposal supports exact heat-bath sampling or a warmer proposal with an explicit Hastings correction. [Original request, p. 031915-2 and Fig. 3](https://doi.org/10.1103/PhysRevE.72.031915)

The exact weighted recurrence is quadratic in the two profile widths for additive scoring. For the projected isolated-gap charge, identical occupancy patterns share a gap state. A separate polynomial recurrence handles a singleton row against an arbitrary profile using only the most recent two row-advancing steps. Local moves can remain in the kernel at any positive frequency.

For at most two distinct observed words with optimal diagonal self-alignments, singleton moves and the split by word type give a non-increasing path from any alignment to the global optimum. One exact profile draw also crosses the specified earlier PAM250 barrier with a quantitative probability bound. Empirical speed and move-frequency selection for heterogeneous protein families remain open. [Pinned barrier draft](https://github.com/vltanh/phylogenetics-open-questions/blob/000ae8b23e11c524074b0c9a525a1434a5247313/answers/packages/hernandezguia2005.3-polymer-crossover/docs/paper.pdf)

Earlier work establishes longer lattice moves, iterative group realignment, and large alignment draws for a tree-based score. The prior general gap-count hardness result concerns arbitrary profiles with affine gap charges. This package gives the conditional sampler and barrier results for the specified projected score. [Godzik and Skolnick](https://doi.org/10.1093/bioinformatics/10.6.587) · [Berger and Munson](https://doi.org/10.1093/bioinformatics/7.4.479) · [Gotoh](https://doi.org/10.1093/bioinformatics/9.3.361) · [Allison and Wallace](https://doi.org/10.1007/BF00160274) · [Kececioglu and Starrett](https://doi.org/10.1145/974614.974626)

Related catalogue work concerns fixed-block separation, affine gap-state complexity and the fixed-move-list crossover. The repository and all-state pull request audit found no earlier answer recorded for this question. [Fixed-block annealing #894](https://github.com/vltanh/phylogenetics-open-questions/pull/894) · [Gap-state counts](../../../answers/answer--kececioglu2004.3-gap-state-bounds.json) · [Gotoh pruning bounds](../../../answers/answer--gotoh1993.1-unpruned-onehot.json)

## Evidence

- [Draft TeX](docs/paper.tex) and [draft PDF](docs/paper.pdf).
- [Exact realignment and traceback implementation](checks/realign.py). For integer scores, the `MergeTable` interface takes two profiles, a substitution function, gap parameters and a rational Boltzmann base. It returns a minimum-energy or sampled merge path. The same module's mixed-step function combines this update with symmetric small moves. [Finite verifier](checks/verify.py) compares both state recursions against full enumeration and checks the proposal, duplicate and jump formulas.
- [Lean definitions](lean/ProfileAnnealing/Defs.lean) and [theorem draft](lean/ProfileAnnealing/Main.lean). Nine proof bodies are unfinished. The manuscript gives the algorithmic time bounds and cooling corollary.
- [Pinned standalone Palomar source archive](submission/palomar-submission.tar.gz). Verify from `submission/` with `sha256sum -c SHA256SUMS`. Lean compilation and Comparator were deferred.

M. Hernández-Guía, R. Mulet and S. Rodríguez-Pérez posed the question and specified the local model. The-Anh Vu-Le directed the research. OpenAI Codex derived the results and drafted the code, checks and Lean statements with AI assistance. Independent mathematical review is pending.
