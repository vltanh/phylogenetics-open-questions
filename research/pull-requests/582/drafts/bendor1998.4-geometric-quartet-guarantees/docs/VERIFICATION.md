# Verification record

The paper and explicit constructions were reviewed independently within the project on December 1, 2026. The review checked all three rectangle laws, both boundary mixtures, unweighted lifting, the use of all labels and of a predetermined record count, permutation averaging and the centroid inequalities. No external peer review is recorded.

| Parameter | Base labels | Individual pair coefficients checked | Score on X | Score on Y | Total weight |
|---|---:|---:|---:|---:|---:|
| 1 | 16 | 120 | 4/3 | 4/3 | 4 |
| 2 | 64 | 2,016 | 14/3 | 8/3 | 10 |
| 3 | 256 | 32,640 | 10 | 4 | 18 |

Each pair coefficient was zero. For parameters one and two the check also formed the translated profiles explicitly and evaluated both output orders directly. For parameter three it enumerated all 2,436 generator tuples over the cells and checked every pair using the translation orbit of its XOR difference. The three-color unit lift at parameter one contains 1,296 distinct four-sets, with all 576 observed pair coefficients zero.

The PDF builds with `latexmk -pdf docs/paper.tex`. The Palomar contract, metadata schema, independent Challenge copy and repository source checks passed. The Lean draft has proof bodies for the declared statements in the Solution. The Challenge contains the expected placeholders. Compilation, independent kernel replay and registry submission are pending.

| Manuscript argument | Lean coverage |
|---|---|
| Lemma 2 | XOR translation permutes each earlier shell. The coordinate/product sampling and pair distributions are manuscript arguments. |
| Lemma 3 | Both correction mixtures, telescoping for every individual coefficient, and the two witness scores. |
| Lemma 4 | Equivalences for the full residue fiber and for the fiber given two fixed colors. The four-set encoding and caterpillar order are manuscript arguments. |
| Theorem 1 | The packing score inequality, ratios and both limiting thresholds. The combinatorial tree packing, grafting and permutation averaging are manuscript arguments. |
| Proposition 5 and ensuing paragraph | Strict comparison for the centroid bound, the local deficit identity and the crossed antipodal value. The signed-Laplacian and recovery proofs are manuscript arguments. |
