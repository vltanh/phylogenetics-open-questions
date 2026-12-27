# Certifying fragment anchors and divide-and-conquer alignment cuts

[`stoye1998.3`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/stoye1998.3.json) proposes finding anchors from local fragments and applying DCA only in long regions between them. This implementation takes a chain of all-row fragments, proposes cuts in the remaining long regions, and solves the constrained affine sum-of-pairs problem exactly by carrying pair gap modes across cuts. [Stoye, §2.3 and §4](https://doi.org/10.1016/S0378-1119(98)00097-3)

Complementary pair costs certify when the restricted optimum is also unrestricted. A missed all-row anchor yields simultaneous pair penalties computed by one minimum cut. In a three-row example the optimum is 22, the baseline pair lower bound is 20, and the cost of breaking the plan is at least 28. The code accepts full-row fragments supplied by other tools and has a local exact-fragment proposal mode. Partial-row fragments, comparable biological accuracy and wall-clock gains on external alignments remain open. [CHAOS/DIALIGN](https://doi.org/10.1186/1471-2105-4-66)

- [Draft PDF](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Solver and checker](checks/verify.py) and [exact results](checks/results.json). Run `python checks/verify.py` from this directory. Run `python checks/verify.py checks/example.json` for the end-to-end example. Supply two or more ungapped words and nonnegative integer mismatch, gap opening and gap extension costs. Optional full-row anchors use zero-based prefix vectors and positive lengths. Pair weights are in row-pair lexicographic order.
- [Lean definitions](lean/AnchorTiles/Defs.lean) and [nine draft statements](lean/AnchorTiles/Main.lean). Every proof is marked unfinished. Lean and Comparator compilation were deferred.
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256). The package pins Lean v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The-Anh Vu-Le directed the research. OpenAI Codex designed the hybrid and its certificate and prepared the paper, executable checks, and draft Lean. Stoye, Chao and colleagues, Carrillo and Lipman, and Stoer and Wagner are credited for the underlying methods.
