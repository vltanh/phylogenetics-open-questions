# Exact QS-Net split weights by sparse enumeration and shared restrictions

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Formal correspondence](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

Given nonnegative sextet weights on n taxa, QS-Net's positive 3|4 weights can be streamed in O(n+s+s(n−6)) expected operations and O(n+s) working space for s active six-taxon supports. A binary alignment can force every septet weight to be positive. The positive full splits with both sides of size at least four are bounded by ten times the number of quadruples on n−3 taxa. Sharing restrictions to eight taxa computes the full weights with both sides of size at least three in O(n⁸) arithmetic and indexing operations and O(n⁷) space.

The algorithms evaluate the published weight formulas before filtering. Alignment initialization of length L costs at most O(Ln⁶) additional work. The sparse bound uses dictionaries. The dense bound uses indexed weights and unit arithmetic, with separate accounting in the paper for the smaller sides. The results concern exact evaluation and asymptotic resources. They do not establish a practical crossover or statistical consistency.

## Example

```sh
python3 -B code/sparse_septets.py checks/dna_counterexample.json
python3 -B code/reconstruct_full.py checks/dna_counterexample.json
```

The [alignment](checks/dna_counterexample.json) gives weight 1/6 to the split {1,2,3} against {4,5,6,7}. Every sextet on the first six taxa has zero weight. Starting with the seven-taxon table avoids loss of this split.

The commands accept a JSON object with `sequences` mapping integer labels to equal-length strings. Each character denotes a state. Alternatively supply a `taxa` list and a `sextets` list. Each record has `left`, `right` and `weight` fields. Use integer counts or rational strings. The full-split program also accepts `septets` with a triple on the left and a quadruple on the right. Missing records mean zero. The output gives positive weights before filtering, with one JSON object per line.

The sparse program streams seven-taxon weights. The reconstruction program constructs a septet dictionary, then uses five seed taxa per window and shares the child tables across candidates. It computes the sextet-dependent full splits. The smaller sides in equations (5) and (6) are discussed in the manuscript.

Tan and colleagues define the split weights and pose the runtime question. The pinned QS-Net implementation supplies the coefficient rows and the initialization order.
