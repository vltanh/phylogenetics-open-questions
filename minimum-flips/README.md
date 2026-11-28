# Time-consistent ancestral interaction reconstruction

[Draft paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean proof](MinimumFlips.lean)

Patro et al. asked in 2011 whether a minimum-cost temporally valid interaction history can be found in polynomial time for a given duplication forest and observed interaction graph. The decision problem is NP-complete. For one duplication per gene family, the exact optimum is a local baseline plus the minimum feedback arc set size of a graph read directly from the observations.

| Input | Result |
| --- | --- |
| Cherry forest, at most two partners per present-day protein | All local minima are attained together |
| Cherry forest, at most three partners | Polynomial time, one extra flip per cyclic strongly connected component |
| Cherry forest, at most four partners | NP-complete and APX-hard even for bipartite observations |
| One perfect binary duplication tree | NP-complete with the same bipartite, degree-four restriction |
| Cherry forest, general observed degrees | Deterministic 3/2-approximation, sharp under the Unique Games Conjecture; NP-hard below 6/5 |
| Acyclic family preferences | Counting optimal strict duplication orders is #P-complete |

The paper also gives an optimum-preserving embedding of every all-present forest into a single tree and an exact algorithm parameterized by the number of branching vertices in a preference component.

A second theorem treats the duplication–mutation with complementarity (DMC) model introduced in 2001. For any supplied binary duplication genealogy, the likelihood ordering of histories reduces exactly to minimizing backward preferences subject to ancestry. The minimum-loss decision problem is NP-complete even with the standard two-gene seed and two given perfect trees. A fixed positive exponential-factor gap holds for the raw likelihood of a single reconstructed history on these hard instances.

## Reproduction

From this directory, with Lean 4.19.0 and Python 3.10 or later:

```sh
lean MinimumFlips.lean
python3 check_small.py
python3 check_dmc.py
```

Lean checks the physical coexistence condition, the attainable lower bound for arbitrary cross-family block lists, the decision-budget reduction, degree inequalities, and the algebraic identities used for the single-tree projection, and the DMC local loss and frontier identities. The SCC algorithms, the combinatorial embedding, the polynomial encodings and the complexity consequences have proofs in the paper. The Python program independently computes shortest histories and compares all 32,768 simple interaction graphs on three cherries. A second independent test compares DMC reverse contractions with the static ordering formula on 32,640 graphs and eight chronologies each.

Rebuild the paper with `tectonic paper.tex` or two passes of `pdflatex paper.tex` in a configured TeX installation.
