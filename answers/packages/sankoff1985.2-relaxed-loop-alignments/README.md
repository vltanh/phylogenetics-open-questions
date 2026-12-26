# Exact RNA folding and alignment with relaxed loop correspondence

For `sankoff1985.2`, the draft removes both hairpin and single-target-loop alignment constraints from Sankoff’s simultaneous optimization. It retains branching equivalence, aligns every corresponding external and multiloop-accessible pair endpoint, and minimizes the original sum of fold energies and column alignment costs. It applies to the specified-phylogeny score by choosing each ancestral column assignment independently. With $r\ge2$ fixed sequences of length at most $n$, the exact algorithm uses $O(n^{4r})$ arithmetic operations and $O(n^{2r})$ table space under Sankoff’s gap-separable multiloop energy.

The algorithm first optimizes chains of 2-loops independently in each row. The resulting tables charge the energy behind each pair whose endpoints must be aligned. A second dynamic program aligns those pairs and uses ordinary substring alignment in the intervening blocks. Two 16-position folds with the same branch configuration admit an identity alignment that maps no unpaired hairpin position to the other hairpin and maps one 2-loop into two distinct loops.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Original question and prior work](docs/sources.md)
- [Numerical checker](checks/verify.py)
- [Lean proofs](lean/SankoffLoops/Core.lean)
- [Standalone pinned Palomar source package](palomar-source.zip)
- [Credits and verification scope](docs/CREDITS.md)

Run `python checks/verify.py` to compare the recurrence scores with flat fold enumeration and an independent alignment path test. This checks 45 instances examining 43,781 distinct anchored choices. It includes up to three rows, negative and forbidden local energies, and a forced branch hidden beneath a 2-loop. The checker compares optimum scores. The manuscript proves how to reconstruct minimizers from the tables.

Lean proves existence of the recurrence tables, global optimality over the original admissible folds and alignments, and attainment of a finite optimum. It also proves the arithmetic inequalities for the stated table counts, ancestral column reconstruction under the supplied minimum condition, and the structural relationships in the example. The runtime bound counts arithmetic and table operations, with numerical energy lookups and fixed $r$.

From `lean/`, run `lake build` and `lake env lake comparator --config=palomar/SankoffLoops/comparator.json`.
