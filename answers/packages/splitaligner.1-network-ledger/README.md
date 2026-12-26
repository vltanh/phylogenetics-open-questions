# Projected split accounting on rooted phylogenetic networks

A fixed network supplies persistent branch coordinates. Project onto the gene's observed taxa, then compute the exact probabilities of branch absence, fusion and split agreement. A projected nontrivial split shared across blobs is already a fixed bridge split. All other splits have at most one owning blob, which permits exact RF and display calculations by local enumeration.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Research note](RESEARCH_NOTE.md) and [verification](VERIFICATION.md)
- [Standalone Lean source](palomar-source.zip) and [checksum](palomar-source.sha256)

Run the reference implementation with Python 3.10 or later. It uses the standard library.

```bash
python code/project.py examples/two-galls.json examples/four-taxon-gene.json
python checks/verify.py
```

The network input gives the root vertex, directed arc endpoints, labels of tip vertices and optional rational incoming weights by reticulation and parent. The gene input gives its observed labels and one side of each split. Arc endpoints identify persistent coordinates. The output gives rational probabilities as strings, records all original members of a bridge coordinate, and uses a canonical unordered split representation. Coordinate fusion counts coordinate groups, including a separate group for each nonbridge arc. The adapter assumes independent parental choices for its joint outputs; the manuscript treats several marginals under dependence. It compares with a supplied fixed network and switching law.

The Lean proofs cover finite bridge-cut separation, local split vocabularies, occupancy, RF, and exact-display products. The local switched-tree construction and attachment masks are derived in the manuscript.
