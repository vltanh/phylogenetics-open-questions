# Minimum-cost sequencing for decisive taxon coverage

Sanderson, McMahon and Steel asked which missing sequences one should obtain to make a taxon-coverage matrix decisive for every unknown unrooted tree. For this deterministic target, minimum-cost acquisition represents weighted Set Cover exactly. The construction needs three fixed loci. Every taxon pair already shares a locus, and all proposed acquisitions sequence the same taxon. A second construction allows *every* missing cell to be bought at unit cost, preserves the optimum, and gives an approximation-preserving reduction. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](https://doi.org/10.1186/1471-2148-10-155)

| Acquisition model | Result |
|---|---|
| Three fixed loci, one eligible cell per candidate locus | The feasible plans are precisely the covers, with identical prices. Budgeted acquisition on this family is NP-complete even for unit prices. Weighted greedy achieves the harmonic Set Cover guarantee. |
| Arbitrary starting matrix, one eligible cell per locus | Exact weighted Set Cover on the initially missed four-way partitions. This universe can grow exponentially in the number of taxa. |
| All missing cells purchasable at unit cost | A cloned construction on \(N=5u^2+u+3\) taxa preserves the optimum of a coverable Set Cover instance on \(u\) elements. Approximation within \((1/2-\varepsilon)\ln N\) is NP-hard for each fixed \(0<\varepsilon<1/2\). |

The unrestricted construction gives NP-completeness on its promised matrix family. The general decision problem lies in the second level of the polynomial hierarchy. The stochastic target of increasing the probability of decisiveness has a separate objective.

## Verification

The standalone Lean 4.37.0-rc1 package compares five theorem statements, including the unrestricted missing-cell budget equivalence. The solution proofs use only `propext`, `Classical.choice`, and `Quot.sound`. The interpretation of four-way partitions in terms of unrooted trees uses Steel and Sanderson's characterization. [Challenge](lean/palomar/Acquisition/Challenge.lean) · [Solution](lean/palomar/Acquisition/Solution.lean) · [Proof audit](docs/REPORT.md) · [Palomar metadata](lean/palomar/Acquisition/formalization.yaml)

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/Acquisition/comparator.json
```

From the project root, run the two standard-library Python checks.

```sh
python checks/verify.py
python checks/unrestricted.py
```

The first checker evaluates restrictions of literal labelled unrooted binary trees, and compares 6,654 plans with the set union test through six taxa. It includes a weighted greedy implementation. The second independently recognizes edited matrices using connectivity of rows that contain both anchors, with 659 cloned-matrix completion checks. To regenerate the PDF, run `pdflatex -halt-on-error paper.tex` twice in `docs/`.
