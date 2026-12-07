# Quadratic sequence-length dependence for bounded MXSCARNA

Tabei et al. propose capping RNA base-pair span and the effective width of the probability consistency transformation to achieve time O(N³L²). A fixed positive posterior cutoff τ gives at most ⌊1/τ⌋ retained entries in every row and column. An exact scatter of sparse base-pair probabilities also preserves the profile scores when gaps widen the profiles. With Rfold for bounded folding, the progressive algorithm takes O(N³L²) time and O(N²L²) space for fixed widths and pass counts. [Tabei et al. (2008), Eq. (3), pp. 13–14](https://doi.org/10.1186/1471-2105-9-33)

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Exact reference kernels](code/bounded.py) and [dense-reference checks](checks/verify.py). Run `python -B checks/verify.py` from the package root. The checks compare consistency and profile projection with their dense forms and cover exact cutoff widths and off-diagonal displacement.
- [Lean proofs](lean/BoundedConsistency/Main.lean) establish cutoff widths, product and average mass, support masking, exact joins and profile projection. The manuscript derives the source HMM assumptions and covers the progressive operation and space bounds.
- [Standalone Palomar source archive](submission.zip) and [checksum](SHA256SUMS). The archive contains the same manuscript, code, verifier and pinned Lean tree.

The source audit used the original paper, the authors' standalone distribution notes and the MXSCARNA source bundled in the MAFFT 7.525 with-extensions archive (SHA-256 2876f4adc1a2de4ed206bc40896763bf208bf1a02bda52f8bfdd91cf52d73e4a). The standalone author notes document Rfold as optional. The reference implements the consistency and projection kernels with exact rational arithmetic. The complete algorithm uses the published bounded-folding and progressive routines as specified in the paper. Empirical alignment accuracy depends on the chosen widths. [MXSCARNA release](https://www.ncrna.org/softwares/mxscarna/dl/) [MAFFT source](https://mafft.cbrc.jp/alignment/software/source.html)

The-Anh Vu-Le directed the catalogue research. OpenAI Codex assisted with the proofs, reference code, manuscript and Lean proofs. The manuscript credits Rfold, MXSCARNA and ProbCons for the algorithms it uses.
