# Capped Robinson–Foulds consensus on independent splits

Deciding whether total capped RF loss is at most a given threshold is NP-complete when the cap is part of the input. The reduction uses binary observations, a common backbone, and one incompatible pair of split choices per variable. The optimum is the same for binary and unrestricted output on this family. The cap equals half the observed support diameter. [Manuscript](docs/paper.pdf)

Huggins and colleagues propose the local loss under half RF. The reduction uses raw split symmetric difference, so halving the cap and threshold translates it to the source convention. Gillis and Vavasis give the sign-matrix threshold hardness used in the reduction. The companion estimator gives all unrestricted optima and an algorithm polynomial for each fixed cap. [Source question](https://doi.org/10.1093/sysbio/syr021) · [Matrix threshold, Theorem 1](https://doi.org/10.1287/moor.2017.0895) · [Unrestricted estimator](../README.md) · [Published ordinary RF endpoint](../../huggins2011.4-published-rf-endpoint/README.md)

- `python solver.py matrix.json` optimizes the implicit antipodal profile of a rectangular sign matrix. Its output includes the chosen tree, raw cap and exact total loss. An input example is `[[1,1,-1],[1,-1,1]]`.
- `python binary_consensus.py profile.json` takes a common-taxon profile, nonnegative rational weights of positive total mass, and a positive rational cap. Each split is the bitmask of the side away from the last taxon. The solver uses the endpoints of a maximal matching as a vertex cover and returns a binary optimum. An input example is `{"taxa":5,"trees":[[3],[5],[]],"weights":["1/2","1/3","1/6"],"cap":2}`.

The paired solver is exponential in the smaller matrix dimension. The general binary solver is fixed-parameter tractable in the vertex-cover size. Cap-only fixed-parameter tractability and empirical predictive performance are open.

~~~sh
python -B checks/verify.py
python -B checks/independent.py
cd lean
lake build
lake env lean scripts/Audit.lean
~~~

The Lean project verifies the finite split geometry, rounding and threshold equivalence, and the observed split and vertex-cover arguments. The claim map identifies the binary completion hypothesis and manuscript complexity scope. [Claim map](CLAIM_MAP.md) · [Comparator](lean/palomar/CappedRF/comparator.json) · [Metadata](lean/palomar/CappedRF/formalization.yaml)

The Formal Phylogenetics project supplied research direction and its catalogue. OpenAI Codex developed the manuscript, software and formalization. [Apache-2.0](LICENSE)
