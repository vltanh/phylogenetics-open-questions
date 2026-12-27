# Structural agreement, sequence diversity, and consensus RNA accuracy

[Höchsmann, Voss and Giegerich, §§7 and 8.2](https://doi.org/10.1109/TCBB.2004.11) first predict individual folds and then align their structures. They choose a compatible common profile by maximizing its retained pairing-node frequencies. They ask when higher conservation of structure and lower conservation of sequence improve the prediction.

The draft treats a fixed admissible profile or an independently selected profile. With independent phylogenetic blocks and a positive expected score gap, a finite-sample bound certifies the original frequency objective. A centered frequency score gives simultaneous native-prevalence certificates from calibrated fold and mapping errors. The relevant concentration size is the reciprocal of the sum of squared block weights. Duplicated rows within a block need not supply more information.

The draft proves that an additional compatible false pair can decrease expected F-score as more independent predicted folds are added, even under perfect native conservation. It also gives a reset model in which the full distributions of predicted structural agreement and sequence identity coincide for two root types even though accuracy moves in opposite directions with divergence. In that model, weighting pair support on an arbitrary stationary phylogeny yields an exact covariance formula in patristic distance.

The catalogue records published tests of other comparative structure predictors and separate covariation-detection results. [Anderson et al., Results](https://doi.org/10.1186/1471-2105-14-149) · [Rivas, Clements and Eddy, Fig. 1](https://doi.org/10.1093/bioinformatics/btaa080)

The analysis leaves adaptive profile clustering and empirical RNAfold error calibration open. It uses abstract finite sequence types and the source’s mathematical score, with no RNAforester rerun.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact finite checker](checks/verify.py), run with `python checks/verify.py`
- [Manuscript-to-Lean map](docs/theorem-map.tsv)
- [Standalone Palomar archive](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256), verified with `python checks/package.py`

Seven Lean proofs remain unfinished. The draft statements cover the independent-block bound, centered scores and simultaneous intervals, false-pair probability, majority monotonicity, matched-conservation laws and covariance. Lean and Comparator execution were deferred.

This package pins Lean `v4.37.0-rc1`, Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, and Palomar v0.4 schema revision `99c678e569c7c4c0772db297c5ddd5e4c9b6322e` with SHA-256 `25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce`.

Matthias Höchsmann, Björn Voss and Robert Giegerich posed the question and supplied the profile criterion. The-Anh Vu-Le directed the research for Formal Phylogenetics. OpenAI Codex developed the draft, wrote the reference checks and prepared the Lean statements.
