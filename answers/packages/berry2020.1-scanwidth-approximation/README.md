# A polynomial-time approximation for edge scanwidth

[berry2020.1](../../../questions/berry2020.1.json) asks whether
edge scanwidth on phylogenetic networks admits an efficient approximation.
This draft gives a polynomial-time worst-case factor of $O(\sqrt n\log^2(n+1))$
for every rooted DAG and $O(\log^2(n+1))$ for bounded outdegree.
Here $n$ counts graph vertices. The result returns a canonical tree extension.
The constant-factor approximation question remains open.

The reduction applies a Minimum Storage approximation separately on each
biconnected block. A largest-child-last traversal of an optimal scanwidth
extension bounds directed cutwidth in terms of scanwidth and outdegree.
Inside a block, maximum outdegree is at most squared scanwidth. Both
inequalities appear with proofs in the [manuscript](docs/paper.pdf) and
[TeX source](docs/paper.tex).

## Source and prior work

- Berry, Scornavacca and Weller pose the question in §1, p. 521 and define
  networks and scanwidth in §2. Their network model allows arbitrary tree-node
  outdegree and counts individual arcs in a scan set. Lemma 5 identifies the
  width of a scan order with its canonical tree extension.
  [Original paper](https://doi.org/10.1007/978-3-030-38919-2_42)
- Holtgrefe, van Iersel and Jones prove the block decomposition in Theorem 3.2
  and Corollary 3.3. Theorem 5.4 proves polynomial running time for the
  cut-splitting heuristic, and §6.4 reports empirical ratios. Theorem 4.11
  gives a slicewise-polynomial exact solver for rooted DAGs.
  [Published paper](https://doi.org/10.1016/j.jcss.2026.103802) ·
  [Author manuscript](https://arxiv.org/html/2403.12734v2)
- Anand's Theorem 6.1 gives a polynomial-time $O(\log n)$ approximation for
  Minimum Storage, whose feasible objects are topological orders and whose
  objective counts individual arcs leaving a prefix. It supplies the
  directed cutwidth subroutine in the draft.
  [Preprint, version 2](https://arxiv.org/html/2610.17237v2#S6)
- The conclusion of van Iersel, Jones and Weller discusses the stronger
  constant-factor question and cites the announced fixed-parameter
  algorithm for exact scanwidth. Searches of the catalogue, Git history
  and open and closed PRs for the stable ID and for “scanwidth” found no
  earlier package for this approximation as of 3 December 2026.
  [Tree Containment preprint, version 2](https://arxiv.org/html/2605.31071v2)

## Checks and formalization

Run `python checks/verify.py` from this directory with Python 3.10 or newer.
It compares the approximation reduction, degree bound, and layout conversion
against exhaustive topological-order oracles on 949 weakly connected DAGs,
then checks a 40-leaf star. `checks/scan.py` implements the block decomposition,
gluing and canonical extension with an injected Minimum Storage solver.

The standalone [Palomar source](palomar-submission.zip) is rooted at the same
Lake project as `lean/`. It pins Lean `v4.37.0-rc1` and Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The three library proofs
`linearComparison`, `blockDegree` and `rootedApprox` contain `sorry`.
The last target states the two width guarantees using an abstract monotone
storage factor and the integral upper bound $\lfloor\sqrt n\rfloor+1$.
A tree extension is represented by its finite rooted ancestor order.
The polynomial running-time argument is in the manuscript.
Lean elaboration and Comparator were deferred.

The-Anh Vu-Le directed the work. OpenAI Codex derived the reduction and
wrote the draft, checks and Lean statements. The cited works supply the
question, the canonical extension and block lemmas, and the Minimum Storage
algorithm.
