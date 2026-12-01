# A graph-cut threshold for weighted multiple alignment with one anchor string

**carrillo1988.6 · Literature and Claimed.** Carrillo and Lipman asked about weighting individual pairs and using different distance measures for different pairs. Published work includes tree-based weights and Manthey's hardness results for unrestricted weighted alignment. The new results settle the complexity threshold for a single anchor of arbitrary length with a singleton in every other row. [Original question](https://doi.org/10.1137/0148063) · [Early weighting methods](https://doi.org/10.1016/0022-2836(89)90234-9) · [Prior weighted hardness](https://doi.org/10.1016/j.ipl.2005.04.010).

For pair-specific metrics, any alignment can be normalized to use one anchor position per distinct anchor symbol. This gives a uniform metric labeling problem, one exact minimum cut for up to two anchor symbols, and a factor-two approximation for any number. Singleton symbols may be absent from the anchor. When the anchor is the fixed word `012`, binary pair weights already give MAX SNP-hardness and NP-complete decision under the common unit metric, using only the same three letters. The L-reduction has constants 14 and 1/2. It addresses a restricted weighted problem. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex).

## Computation

Run `python -B checks/verify.py` with the Python standard library. The exact minimum-cut solver in `checks/anchor.py` accepts an anchor, singleton rows and a dictionary mapping supported row pairs to their weighted metrics. It returns a minimum score and the actual alignment columns for anchors with up to two distinct symbols.

The checks compare 160 small raw alignment grids, 130 minimum-cut solutions, 100 isolating-contraction instances, 11,556 vertex labelings in the hardness reduction and a complete uncontracted alignment grid for one gadget. Integer arithmetic and a fixed seed make the checks reproducible.

## Formalization

There are 16 uncompiled Lean targets and six explicit remaining proof obligations. The statements include the actual column scores, raw-to-canonical normalization, the binary cut, isolating contractions, degree sums, the one-anchor gadget and the decoding bound. The complexity-class encodings and the external algorithmic inputs are paper-level arguments. No Lean build or kernel replay was run. [Definitions](lean/AnchorCut/Defs.lean) · [Draft proofs](lean/AnchorCut/Results.lean) · [Challenge](lean/palomar/AnchorCut/Challenge.lean) · [Palomar metadata](lean/palomar/AnchorCut/formalization.yaml).

Standalone package branch `packages/carrillo1988.6`.
