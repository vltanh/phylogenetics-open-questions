# Marking invisible splits in four-tree hybridization

**Result status Partial.** One fresh taxon per invisible split makes that split visible in an augmented compact witness while preserving rank. For normalized four-tree instances, the manuscript gives a constructive search whenever a suitable witness has its deletion forest on the candidate list. The time is single exponential in \(k\) when the invisible-split count is \(O(k/\log(k+2))\), or when all splits are fully visited and the positions in each colour have bounded width. The latter promise also permits a linear number of invisible splits. The unrestricted four-tree single-exponential question remains open.

- [Manuscript](docs/paper.pdf)
- [Lean theorem targets](lean/palomar/MarkedSplits/comparator.json)
- [Standalone package](submission.zip)

Lean, NanoDa and verified Con-Ron accepted 16 scoped statements. They cover local marker insertion and visibility, rank and contracted-forest bounds, and finite width-controlled enumeration. The manuscript gives the complete conditional search arguments.

The Python module `algorithm/markers.py` constructs the augmentation from a supplied compact witness and its four images. The companion `algorithm/signature.py` reconstructs a signature from its specified local port data.

Build the Lean project from the standalone package.

```sh
sha256sum -c MANIFEST.sha256
cd lean
lake build
```
