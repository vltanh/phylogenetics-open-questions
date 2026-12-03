# Instantaneous double changes in the dinucleotide phylo-HMM

[Siepel and Haussler, §2.6, pp. 420–421](https://doi.org/10.1089/1066527041410472) ask to allow instantaneous changes in both coordinates of their 16-state R2, R2S and U2S models. The draft gives all three nested extensions and proves that they add 72, 42 and 78 independent rate coefficients, respectively. The same conditional emission and HMM forward recursions apply. The source’s R2S exchangeability tie is retained, with frequency symmetry stated explicitly when strand invariance of the full rate matrix is wanted.

A pair-matrix ratio at a rooted branching point gives a signed generator lag. Its determinant determines the lag in units of negative generator trace, even when the actual branch times are unknown. The principal logarithm or a combination of incommensurate lags identifies the trace-normalized generator. A stationary reversible generator needs only one positively separated leaf pair. A genuinely strand-invariant, single-category conditional model recovers its raw ordered-column block law from the observable first-column and conditional laws. The draft also gives an exact U2S counterexample at commensurate times. The pair has identical leaf laws and assigns a positive versus zero rate to one particular double change.

The catalogue separately credits the published 16-state RNA pair models with double changes. [Savill, Hoyle and Higgs, Table 1 and Fig. 3](https://doi.org/10.1093/genetics/157.1.399)

The checked PHAST source still sets distance-two entries to zero in the three named constructors. [PHAST revision 5b206f0](https://github.com/CshlSiepelLab/phast/blob/5b206f0d21611f6d9d4da0f866f75a528381c388/src/lib/phylo/phast_subst_mods.c#L1295)

The package describes the statistical model and population identification. It does not modify PHAST or fit a biological data set. Identifying a general unobserved mixture of phylo-HMM categories remains outside the result.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Reference checks](checks/verify.py), run with `python checks/verify.py`
- [Manuscript-to-Lean map](docs/theorem-map.tsv)
- [Standalone Palomar archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256), verified with `python checks/package.py`

The checker verifies the combinatorial and cycle identities exactly and checks signed-lag and conditional recovery on numerical examples. Seven Lean proofs remain unfinished. Lean and Comparator execution were deferred.

This package pins Lean `v4.37.0-rc1`, Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, and Palomar v0.4 schema revision `99c678e569c7c4c0772db297c5ddd5e4c9b6322e` with SHA-256 `25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce`.

Adam Siepel and David Haussler posed the question and supplied the original model. The-Anh Vu-Le directed the research for Formal Phylogenetics. OpenAI Codex developed the draft, wrote the reference checks and prepared the Lean statements.
