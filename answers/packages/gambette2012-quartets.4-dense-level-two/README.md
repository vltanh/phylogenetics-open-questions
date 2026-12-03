# Dense quartet consistency is NP-complete at level two

[gambette2012-quartets.4](../../../questions/gambette2012-quartets.4.json)
asks for a polynomial-time algorithm on dense positive quartet sets at fixed
level, including simple unrooted networks. The draft proves NP-completeness
at level two for both the general and simple witness classes, even with at most two listed quartets per four-set. Consequently
an algorithm valid for every fixed level would imply $\mathrm P=\mathrm{NP}$.
The proof leaves larger level caps and one-quartet-per-four-set inputs open.

The reduction from graph 3-colorability assigns colors to the three arms
of a theta. The earlier six-anchor gadget forces the central theta in
every level-two realization. Two cross pairings with each anchor pair
force adjacent graph vertices onto different arms. A single order, read
from a common endpoint of every arm, supplies a positive quartet for each
four-set while preserving every witness obtained from a proper coloring.
[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

## Source comparison

- Gambette, Berry and Paul define a level bound per blob in Definition 2,
  and use two vertex-disjoint paths for quartet display in Definition 4.
  The density condition following Definition 4 permits several listed
  pairings on one four-set. Problem 1 and §8 use positive containment.
  [Original article](https://doi.org/10.1142/S0219720012500047)
- Keijsper and Pendavingh solve positive dense consistency at level one
  in $O(n^6)$ time by a binary linear system, including the simple case.
  Their §4 algorithm and §5.1 discussion have the same density quantifier.
  [Published level-one result](https://doi.org/10.1007/s11538-014-0022-z)
- The earlier catalogue draft gives the six-anchor forcing proof and
  uses circular quartet ordering to prove hardness on unrestricted
  level-two input. It explicitly leaves the dense problem open.
  PR #51 concerns computing the quartet profile of a given network.
  Repository, GitHub PR and primary-literature searches located no prior
  proof of the dense reduction.
  [Earlier draft](../gambette2012-quartets.3-level-two/README.md) ·
  [PR #51](https://github.com/vltanh/phylogenetics-open-questions/pull/51)
- The starting NP-complete problem is Graph 3-Colorability, proved in
  Theorem 2.1 of Garey, Johnson and Stockmeyer.
  [3-colorability theorem](https://doi.org/10.1016/0304-3975(76)90059-1)

## Checks and draft formalization

`checks/reduce.py` constructs the quartet system, and
`python checks/verify.py` checks it using an independent disjoint-path
routine. The finite checks cover 121 ordered colorings, all 20,160 anchor layouts,
and 90 arbitrary placements of two vertices relative to the anchors. They
also compare graph colorability and the constructed ordered witnesses
on every graph up to four vertices.

The [standalone Palomar archive](palomar-submission.zip) pins Lean
`v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
Lean uses finite vertex and edge identifiers so that the network model
allows parallel edges while counting degrees and bridge deletions by
edge identity. The six unfinished proof targets cover theta display, both
anchor tables, both dense reductions and the linear certificate bound.
The polynomial-time argument and the NP-completeness corollary are in
the manuscript. Compilation and Comparator were deferred.

The-Anh Vu-Le directed the research. OpenAI Codex developed the
3-coloring reduction and wrote the manuscript, checks and draft Lean.
The original question and the earlier six-anchor argument are credited
in the manuscript.
