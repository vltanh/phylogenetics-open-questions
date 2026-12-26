# Sampling and exact distance fibres for reticulations with arbitrarily many parents

**Catalogue question:** `willson2012.1`, the higher-indegree extension of Willson's
tree-average-distance parameter reconstruction ([2012, Section 6](https://doi.org/10.1186/1748-7188-7-13)).

**Scope:** partial progress on the original question. The results give a local inverse for
arbitrary upstream distance scaffolds when inheritance probabilities are known, and a complete
sampling-dependent classification for a specified star-reticulation topology when they are
unknown. They do not recover an unknown topology or close the question for all normal networks.

## Results

### 1. A local inverse with an arbitrary upstream scaffold

A hybrid tip `y` chooses among any finite number of parent attachment points `q_i` with known
positive probabilities `p_i`. Each parent has a private anchor `x_i` of pendant length `b_i`.
The hybrid pendant length is `c`, and `r` is an observed root or outgroup. Write

- `R_i = d(r,x_i)`, `R_y = d(r,y)`;
- `D_ij = d(x_i,x_j)`, `Y_i = d(y,x_i)`.

Then

\[
b_i=\frac{Y_i-\sum_jp_jD_{ij}-R_y+\sum_jp_jR_j}{2p_i},
\qquad
c=R_y-\sum_jp_jR_j+\sum_jp_jb_j.
\]

Subtracting the recovered pendant lengths from off-diagonal anchor distances, and setting the
diagonal to zero, also recovers the entire upstream distance scaffold.
The theorem permits every finite parent set and every scaffold with zero diagonal. It does not
assert that the scaffold determines a network topology.

### 2. The complete positive fibre for star reticulations

The specified topology uses Willson's observed-root convention and has a common stem of length
`t`, parent arms `a_i`, private anchors of
length `b_i`, zero-length reticulation edges, and hybrid pendant length `c`. A calibrated-parent
set `C` has an additional private sampled tip at each parent. All nonreticulation lengths and
inheritance probabilities are strictly positive.

The full sampled distance matrix determines

\[
u_i=a_i+b_i,\quad v_i=p_i a_i,\quad t,\quad c,
\]

and the arm and witness lengths at every calibrated parent. Every indistinguishable positive
parameter point is uniquely described by

\[
\sum_i q_i=1,\qquad q_i=p_i\ (i\in C),\qquad q_i>v_i/u_i,
\]

followed by `a'_i = v_i/q_i` and `b'_i = u_i-v_i/q_i`. This describes the entire fibre of the
complete distance matrix.

### 3. A sharp sampling criterion

All parameters are identifiable **if and only if at most one parent is uncalibrated**.
When two parents are uncalibrated, an explicit interval of probability transfers gives distinct
positive networks with the same complete distance matrix. This holds for every indegree and
every positive parameter point, rather than only for a finite collection of examples.

Willson's unknown-probability theorem assumes a particular grandparent/taxon configuration.
An uncalibrated star does not satisfy that hypothesis. The ambiguity result is not a
counterexample to his theorem.

## Paper and formal statements

The draft is [`docs/paper.tex`](docs/paper.tex), with the compiled paper in
[`docs/paper.pdf`](docs/paper.pdf). It includes the model, motivation, related work, all proofs,
a worked exact-rational example, and a declaration-by-declaration account of the formalization.

| Paper result | Main Lean declaration |
| --- | --- |
| Arbitrary-scaffold inverse | `scaffold_pendant_inverse`, `scaffold_child_inverse`, `scaffold_identifiable` |
| Complete observable summary | `sameDistances_iff_summary_eq` |
| Complete positive parameter fibre | `probabilityFiber_iff`, `complete_fiber`, `fiber_realization` |
| Known-probability length recovery | `known_probabilities_identify` |
| Exact sampling criterion | `identifiable_iff_sampling` |
| Interval of distinct alternatives | `transfer_in_fiber`, `transfer_parameters_distinct` |

All library declarations are in namespace `MultiParent`. The formal model defines the path
distance in each displayed tree by explicit formulas for every pair of sampled tips, then takes
the finite weighted average. The general scaffold theorem uses the explicitly stated
attachment-distance equations. There is no hidden assumption of the desired inverse or of
uniqueness. A general directed-graph encoding of arbitrary normal networks is outside this
formalization's scope.

## Verification performed

All six library modules and the independent Challenge and Solution compiled
with the pinned native Lean compiler. The 19-declaration audit found only
`propext`, `Classical.choice` and `Quot.sound`. The complete definitions and
six Challenge/Solution statements agree. Independent rational checks passed
36 unique reconstructions, 18 ambiguity constructions, the non-star scaffold
inverse and the paper example.

The separate sandboxed comparator could not run in this environment because
bubblewrap cannot create its required `NETLINK_ROUTE` socket. No comparator or
NanoDa success is claimed. See the [batch verification record](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/research/notes/NETWORK_ESTIMATION.md#verification).

## Reproduction

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/MultiParent/comparator.json
cd ..
python3 checks/verify.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The solution imports only proved library modules;
it does not import the independent challenge. The challenge contains six designated theorem
holes. The shared definitions are copied verbatim and checked by the synchronization script.
The axiom audit permits only `propext`, `Quot.sound`, and `Classical.choice`.

[`checks/verify.py`](checks/verify.py) is also a usable exact-rational reconstruction module.
It independently builds the displayed trees as weighted adjacency lists and computes their
unique-path distances. The checks cover 36 unique reconstructions, 18 full-matrix ambiguity
constructions, an arbitrary non-star scaffold, and the paper's exact example. These checks
validate the graph interpretation of the formulas; the uniform theorems are proved in Lean.

## Palomar package

The project path is `willson2012.1-multiparent-distance-fibres/lean`. The submission files are
under [`lean/palomar/MultiParent/`](lean/palomar/MultiParent): independent Challenge, proved
Solution, comparator configuration, and `formalization.yaml`. The metadata records the
restricted scope and the role of AI assistance. No submission to an external registry is made
by this package.

## Remaining work

The original higher-indegree question remains open for general normal networks. A global
extension needs a graph-level reduction showing when the local inverse can be repeatedly
applied and how it interacts with neighbouring reticulations. Unknown inheritance probabilities
over arbitrary non-star scaffolds and error guarantees for noisy input distances also remain
outside this result. Numerical divisions by small inheritance probabilities make a stability
analysis especially relevant before statistical use.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex (GPT-6 Astra Pro) developed the arguments,
formalization, exact-rational checks, and draft paper. No independent human review or priority
verification is claimed. Apache-2.0, under the repository [license](../../../../../LICENSE).
