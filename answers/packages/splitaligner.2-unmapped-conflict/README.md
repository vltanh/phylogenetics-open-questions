# Alternative internode support from unmapped gene-tree splits

For each gene, retaining the unmapped
splits preserves every local quartet that supports either alternative to
the reference branch. A pooled split histogram loses this information.
The two ensembles in the paper differ on five taxa with three genes each,
even when each gene's matched reference splits are known.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex).
- [Native sidecar reader](code/native.py) and [exact checks](checks/verify.py).
- [Prior work and scope](RESEARCH_NOTE.md) and [verification](VERIFICATION.md).
- [Standalone Lean archive](palomar-source.zip) and [checksum](palomar-source.sha256).

Run SplitAligner Fast with free gene trees in full or support scope using
the default unmatched export. Select an internal axis from `context.json`.

```sh
splitalignerfast --reference species.nwk --genes genes.tsv --scope support --out native-output
python code/native.py native-output --axis 2
python checks/verify.py
sha256sum -c palomar-source.sha256
```

The reader reports its four incident taxon blocks, the number of decisive
genes, whole-split counts, quartet counts, equal-locus quartet fractions,
and an incompatible split histogram stratified by coverage. The three
quartet columns and the unresolved column refer to observed gene
topologies. With singleton blocks and one designated outgroup the result
is a rooted three-taxon conflict tally.

Lean checks the finite ledger identities, alternative witness equivalence, the whole-split forward implication, and the pooled-histogram example. The manuscript derives the tree-path converse and the compressed-tree dynamic program.
