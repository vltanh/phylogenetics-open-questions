# Prescribed-root orientation of cuttable networks

Work on [vaniersel2026-class.1](../../../questions/vaniersel2026-class.1.json).

Every unrooted binary 4-cuttable network has a tree-child orientation at every prescribed edge. The algorithm takes linear time and space and allows the root inside a blob. The unrestricted prescribed-root problem is NP-complete by the original reduction, whose positive construction uses a fixed pendant edge.

The paper also gives a many-one reduction for general Unrooted Tree-Basedness, complements the published construction of support trees for 2-cuttable networks, and proves that partial-leaf Unrooted Tree Containment is NP-complete for every fixed cuttable parameter. The last result concerns a query whose leaves may be a proper subset of the network leaves.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and scope audit](docs/RESEARCH.md)
- [Python prototype](src/cuttable_root.py) and [synthetic checks](checks/verify.py)
- [Lean and Palomar draft](lean/README.md)
- [Submission manifest and instructions](SUBMISSION.md)

Run `python -B checks/verify.py` from this directory. All four Lean target proofs are unfinished, and Lean and Comparator compilation are deferred.
