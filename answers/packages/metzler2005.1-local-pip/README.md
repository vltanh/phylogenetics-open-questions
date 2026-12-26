# Certified joint profile realignment and NNI under PIP

This package advances `metzler2005.1` with a local tree and alignment optimizer under the Poisson indel process. It preserves the four within-subtree profiles around an internal edge, considers all three NNI resolutions on the supplied core parameter grid, and optionally preserves chosen anchor columns. The [paper](docs/paper.pdf) proves cached subtree-message identities, profiles out the insertion rate, and gives a cardinality-free dynamic program with a likelihood guarantee of at least half the best score over that neighborhood. An optional count-aware recurrence resolves candidates when the fast bounds are insufficient. [Original question, Section 4](https://doi.org/10.1007/3-540-27110-4_11) · [PIP likelihood formula](https://doi.org/10.1073/pnas.1220450110)

## Run

Python 3.10 or later is sufficient.

```sh
python checks/local_pip.py checks/example.json --exact
python checks/local_pip.py checks/joint-example.json
python checks/verify.py
python checks/verify.py --exhaustive-witness
```

The input supplies four rooted arms, a current alignment, four attachment edge factors, the current central edge factors and an optional grid for the central edge. Each arm is a taxon name or a nested list of edges and child arms. An edge is a pair of rational survival and Jukes–Cantor decay factors in `(0,1]`, or one factor supplying both. Specify rational factors as exact strings such as `"7/10"`. Zero-length edges have both factors equal to one. The root is placed on the end of the core containing arm 0. With reversible stationary substitution, rerooting does not change the likelihood. The partner index in `1,2,3` selects the other arm on that end. An anchor is a zero-based alignment column in which every arm contains a residue.

The command returns the locally reconstructed alignment, selected split, width bounds, and the profiled insertion-to-deletion rate. The fast mode always includes the incumbent and reports any certified optimality decision. With `--exact`, count-aware fallback certifies the local optimum on the supplied panel. The optional exhaustive witness check takes longer than the default suite.

The package uses marginal PIP likelihood after integrating out birth, death and residue histories. Complete-history TKF/FID optimization, continuous branch search and large biological-data benchmarks remain open.

The [Lean draft](lean/LocalPIP/Main.lean) has ten unfinished proofs. Lean compilation and Comparator were deferred. The standalone Palomar archive includes the paper, reference implementation, exact checks and dependency pins.

Dirk Metzler, Roland Fleißner, Anton Wakolbinger and Arndt von Haeseler posed the question. Alexandre Bouchard-Côté and Michael Jordan introduced PIP. The-Anh Vu-Le directed the research. OpenAI Codex developed the local optimizer, proofs, checks and draft Lean statements.
