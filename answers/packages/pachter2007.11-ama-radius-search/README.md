# Certified metric-radius search for expected alignment accuracy

Schwartz proposes using the metric structure of alignment accuracy to guide alignment search. The native AMA loss at gap factor one admits a certified search radius and a lower bound outside any radius. Distance-constrained pair suffixes give a consistent A* bound with a shared distance budget.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior work](SOURCE_AUDIT.md)
- [Exact decoder](checks/ama_radius.py) and [synthetic checks](checks/verify.py)
- [Lean proofs](lean/AMARadius/Main.lean), [pinned dependencies](lean/lake-manifest.json) and [Palomar metadata](lean/palomar/AMARadius/formalization.yaml)
- [Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Run `python checks/verify.py` with Python 3.10 or later. It checks completed and interrupted searches against exhaustive display enumeration, tests the pair suffix tables and consistency inequalities, and constructs synthetic pair posterior tables by enumerating paths of a normalized HMM.

Construct a `Problem` with row lengths, an anchor display and match-posterior tables for every pair of rows. Each display column lists the row indices that consume a residue in it. Tables can use exact fractions. Use `search(problem)` for a global certificate or pass `radius` to restrict the search. Set `max_expansions` to bound the work and return a feasible loss and lower bounds for the ball and the full space. The function `first_improvement` returns the nearest lower-loss endpoint or certifies the anchor's optimality. Search can be exponential in the number of rows.

Lean proves the finite partner-label triangle, margin and radius bounds, the combination of inside and outside bounds, and admissibility and consistency under additive projected suffix witnesses. The manuscript gives product-space sharpness, the prefix graph, min-plus convolution and A* frontier analysis. The metric distance of an endpoint describes its difference from the anchor. Paths of single-residue edits, cooling schedules and empirical alignment accuracy are open.
