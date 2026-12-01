# Verification record

The paper and explicit constructions were reviewed independently within the project on December 1, 2026. The review checked all three rectangle laws, both boundary mixtures, unweighted lifting, the use of all labels and of a predetermined record count, permutation averaging and the centroid inequalities. No external peer review is recorded.

| Parameter | Base labels | Individual pair coefficients checked | Score on X | Score on Y | Total weight |
|---|---:|---:|---:|---:|---:|
| 1 | 16 | 120 | 4/3 | 4/3 | 4 |
| 2 | 64 | 2,016 | 14/3 | 8/3 | 10 |
| 3 | 256 | 32,640 | 10 | 4 | 18 |

Each pair coefficient was zero. For parameters one and two the check also formed the translated profiles explicitly and evaluated both output orders directly. For parameter three it enumerated all 2,436 generator tuples over the cells and checked every pair using the translation orbit of its XOR difference. The three-color unit lift at parameter one contains 1,296 distinct four-sets, with all 576 observed pair coefficients zero.

The PDF was rebuilt with Tectonic from the retained LaTeX source. All fourteen original targets pass the pinned complete Lean build and target axiom audit. The import-all audit checks 82 public/private/generated declarations; only `propext`, `Classical.choice` and `Quot.sound` are permitted. Comparator checks the same targets with con-ron (9,043 declarations in verified mode), NanoDa and Lean default. The independent Challenge contains its expected target placeholders and does not import the project. Exact shared definitions, the official metadata schema, registry source requirements, original signature fidelity, proof-route boundaries and deterministic archive checks pass. No external registry submission is recorded. Actual receipts are in [kernel-verification.json](../checks/kernel-verification.json).

| Manuscript argument | Lean coverage |
|---|---|
| Lemma 2 | XOR translation permutes each earlier shell. The coordinate/product sampling and pair distributions are manuscript arguments. |
| Lemma 3 | Both correction mixtures, telescoping for every individual coefficient, and the two witness scores. |
| Lemma 4 | Equivalences for the full residue fiber and for the fiber given two fixed colors. The four-set encoding and caterpillar order are manuscript arguments. |
| Theorem 1 | The packing score inequality, ratios and both limiting thresholds. The combinatorial tree packing, grafting and permutation averaging are manuscript arguments. |
| Proposition 5 and ensuing paragraph | Strict comparison for the centroid bound, the local deficit identity and the crossed antipodal value. The signed-Laplacian and recovery proofs are manuscript arguments. |
