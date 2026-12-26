# Phylogenetic mimicry beyond one nearest-neighbor interchange

This draft addresses [allman2012.2](../../../questions/allman2012.2.json). It gives a four-class single-tree CFN mixture on six leaves whose law agrees exactly with an unmixed tree two NNI moves away. For any pair of resolved binary trees it also gives positive finite mixtures that mimic an open set of unmixed target laws. The bounds are $2^{n-1}$ classes for CFN and $2^n-n$ at a fixed unequal stationary frequency. All source internal lengths can be shared across the classes.

Theorem 31 of Matsen, Mossel and Steel proves the one-NNI restriction for two CFN classes. Their Propositions 14–15 give affine dimensions for binary star mixtures and Proposition 22 treats resolved quartet targets of star mixtures. Allman, Rhodes and Sullivant's Theorem 2 lifts a quartet mimic by attaching common ends. Their closing paragraph on local over-parameterization asks for extensions and explicitly raises the possibility of more than one NNI. [Matsen, Mossel and Steel (2008)](https://doi.org/10.1007/s11538-007-9293-y) · [Allman, Rhodes and Sullivant (2012)](https://doi.org/10.1093/sysbio/sys064)

The all-state PR and catalogue audit found no earlier package on this exact question. Related four-taxon mimicking and star-polytope work is cited in the manuscript. The classification at three CFN classes and the thresholds for other model families remain open.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Positive-grid construction](checks/construction.py) and [exact checks](checks/verify.py)
- [Lean draft](lean/QuartetMimicry/Results.lean), with seven unfinished proofs
- [Standalone Palomar archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256)

Run `python checks/verify.py`, `python checks/sync_palomar.py`, and `python checks/package.py` from this package. The exact checks cover all 64 site-pattern probabilities of the six-leaf CFN example and both symmetric and asymmetric five-leaf grid examples. The draft Lean code uses split families and centered moments and states the equality of the resulting finite pattern laws. The external phylogenetic interpretation of the split family and the exact NNI-distance argument are in the manuscript. Lean and Comparator execution are deferred.

The mathematical sources are credited in the manuscript. The-Anh Vu-Le directed the catalogue research. OpenAI Codex developed these constructions and prepared the package.
