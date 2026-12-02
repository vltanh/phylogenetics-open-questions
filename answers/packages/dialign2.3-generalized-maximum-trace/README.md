# Exact branch-and-cut for the DIALIGN segment objective

[Question `dialign2.3`](../../../questions/dialign2.3.json) asks
for an alternative to irrevocable greedy additions in DIALIGN 2.
The objective is the sum of weights of jointly realizable diagonals.
A diagonal specifies the consecutive residue pairs in two ungapped
segments. The overlap weight used to order the greedy choices is a
priority score. The segment objective and that priority are distinct
in the source's description of individual iterations. [Morgenstern
(1999), pp. 212–213, Fig. 2 and p. 217](https://doi.org/10.1093/bioinformatics/15.3.211)

Lenhof, Morgenstern and Reinert, explicitly cited in the question,
formulate and implement a branch-and-cut solver in the same journal
issue. In the Generalized Maximum Trace graph, each diagonal is an
all-or-none block of undirected alignment edges. Fixed directed arcs
order successive residues of each input. A feasible choice must
exclude every critical mixed cycle containing order arcs. Theorem 1
proves both directions. If a multiple alignment exists, each selected
match is within a column and order arcs go forward. In the other
direction, contract the connected components of selected alignment
edges and order the resulting acyclic graph topologically to form
columns. The integer program has one binary variable per diagonal,
sums its specified weight, and for each critical cycle requires at
least one block used by that cycle to be omitted. The formulation
covers any specified finite input library of weighted diagonals.
[Lenhof, Morgenstern and Reinert (1999), pp. 203–207, Theorem 1
and the integer program](https://doi.org/10.1093/bioinformatics/15.3.203)

## What the experiments establish

The DIALIGN benchmark uses the diagonals of the first pairwise passes
as its library. It evaluates the original greedy set for that same
library as a lower bound, using the segment weight from Morgenstern
et al. (1998) in both calculations. For the 18 prion sequences the
exact score is 59,862.5, compared with 53,475 for greedy. The exact
run took 144 minutes. In the DIALIGN-library six-globin run the
greedy 1,346.99 was already optimal. The separately reported
1,278-to-2,067 improvement on six globins uses the LOCAL library and
different weights. These computations certify the specified input
libraries. The formulation also accepts all positive-weight diagonals.
The reported benchmarks use the sparse libraries. [Lenhof, Morgenstern and Reinert
(1999), pp. 207–209 and Figs. 6–7](https://doi.org/10.1093/bioinformatics/15.3.203)

The segment-weight formula in the sparse DIALIGN experiment is from
the same development of local-and-global diagonal scores cited in
DIALIGN 2. [Morgenstern, Atchley, Hahn and Dress (1998), pp.
115–121](https://cdn.aaai.org/ISMB/1998/ISMB98-014.pdf) A related
catalogue draft optimizes consistency of the induced-overlap priority
for a fixed focal diagonal and keeps greedy library-wide selection. [`morgenstern1996.1`, PR #926](https://github.com/vltanh/phylogenetics-open-questions/pull/926)

The mathematical result and implementation are due to Lenhof,
Morgenstern and Reinert. The-Anh Vu-Le directed the catalogue
research. OpenAI Codex checked the original question, the published
formulation and the scope of the experiments.
