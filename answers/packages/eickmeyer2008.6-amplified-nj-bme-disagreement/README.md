# Large topological disagreements between neighbor joining and balanced minimum evolution

This draft addresses the support of the disagreement law in [eickmeyer2008.6](../../../questions/eickmeyer2008.6.json). An explicit seven-leaf block gives different rooted NJ and BME outputs with no common proper clusters. Replacing a chosen backbone label by such a block adds six leaves and ten to the full Robinson–Foulds distance. For every \(n\ge34\) this yields an open set of strict metrics where the two outputs have full RF distance at least \(5(n-33)/3\). Dividing by \(2(n-3)\) gives an asymptotic lower bound of \(5/6\) for the largest achievable disagreement.

Figure 4 of the [source paper](https://doi.org/10.1186/1748-7188-3-5) instead reports conditional frequencies under uniform spherical sampling in the positive orthant. The constructed open sets give positive measure for arbitrarily large discrepancies. Their relative probabilities and the most frequent output classes remain open. The source also reports supplementary computations through ten taxa. Its original software endpoint could not be opened during this audit. The sibling [PR 1321](https://github.com/vltanh/phylogenetics-open-questions/pull/1321) considers agreement rates and a different lift preserving a fixed small discrepancy. The block construction here adds further discrepancy.

- [Manuscript TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- `python checks/verify.py` enumerates all 10,395 anchored local trees, checks each local NJ threshold, audits the split-penalty bound through six leaves, and traces both exact NJ tie orders for several lifted inputs. Global BME optimality on the large inputs follows from the block argument in the manuscript.
- `python checks/sync_palomar.py` checks the draft Challenge and Solution signatures.
- `python checks/package.py` verifies the [standalone Palomar source package](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.sha256).

[Model.lean](lean/DisagreementLift/Model.lean) defines binary leaf-labeled trees, path weights, agglomeration histories, input stability, the seven-leaf block and the lift. Split families store both sides of each split and full RF divides the side symmetric difference by two. [Results.lean](lean/DisagreementLift/Results.lean) states the local certificate, split penalty, block lift and large-distance corollary. The measure interpretation is in the manuscript. Five library proofs remain unfinished. Lean compilation and Comparator are deferred.

Kord Eickmeyer, Peter Huggins, Lior Pachter, and Ruriko Yoshida formulated the question. The-Anh Vu-Le directed the research. OpenAI Codex developed the simultaneous lift, exact checks, manuscript and Lean draft for Formal Phylogenetics.
