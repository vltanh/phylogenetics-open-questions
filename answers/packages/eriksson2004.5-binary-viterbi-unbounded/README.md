# Binary Viterbi polytopes have unboundedly many vertices

**Result status: Claimed.** This unpublished research draft disproves the uniform vertex bound in Eriksson's 2004
Conjecture 4, catalogue question **`eriksson2004.5`**. For every integer `k ≥ 1`
it constructs a rooted full binary tree with

\[
n_k=30k^2+42k-1
\]

vertices and at least `k + 1` distinct exposed vertices of its binary Viterbi
polytope. Consequently, the largest vertex count among trees with **at most**
`n` vertices grows at least on the order of `√n`. This does not assert a bound
of that order at every exact tree size or determine the optimal growth rate.

The model is the fully observed homogeneous two-state model with four
independent transition parameters used in the
[original paper](https://www.nickeriksson.com/pdf/phylogenetic-paper.pdf).
Rows are not constrained to sum to one. The result makes no claim that all
constructed profiles are attained by row-normalized stochastic matrices.

The [paper](docs/paper.pdf), [LaTeX source](docs/paper.tex),
[Lean proof draft](lean/BinaryViterbi/Main.lean), and
[submission instructions](submission/README.md) are included.
**The pinned Lean/Mathlib project builds.** All twelve original targets pass independent Challenge comparison with both Lean and NanoDa kernels. The enforced whole-library/Solution audit checks **333 declarations**, permitting only `propext`, `Classical.choice`, and `Quot.sound`. No Palomar registry submission or human endorsement is claimed. See [integration review](docs/REVIEW.md).

## What the construction proves

For a labeling of every vertex by `0` or `1`, let `bᵢⱼ` count the directed
parent-to-child edges of type `i → j`. The polytope is the real convex hull of
these four-component integer vectors. The construction creates `k` independent
changes of slope in the support function on the face `b₁₁ = 0`.

Write

\[
L_k=15k^2+21k,\qquad A_k=5k^2+6k+\lfloor k/2\rfloor,
\qquad \delta_k=\begin{cases}1&k\text{ even},\\0&k\text{ odd}.\end{cases}
\]

For `1/(2k+3) ≤ q ≤ 1`, the exact face support is

\[
\max_{b_{11}=0}\bigl(b_{01}+(1-q/2)b_{10}\bigr)
=L_k+A_k(3-q)-\delta_k+\sum_{j=1}^{k}\max\{0,1-(2j+1)q\}.
\]

For `r = 0,…,k`, put `Cᵣ = Aₖ + r(r+2)` and
`Iᵣ = Lₖ + 3Aₖ − δₖ + r`. At `qᵣ = 1/(2r+2)`, the uniquely maximizing
exponent vector is

\[
(b_{00},b_{01},b_{10},b_{11})
=(n_k-1-I_r,\ I_r-2C_r,\ 2C_r,\ 0).
\]

There can be multiple maximizing labelings, but their exponent vectors agree.
The full-polytope functional

\[
b_{01}+(1-q_r/2)b_{10}-n_k b_{11}
\]

exposes exactly this vector. Since `Cᵣ` is strictly increasing in `r`, these
are `k+1` distinct genuine extreme points. The proof includes the passage from
literal tree labelings to the support recurrence, and from strict maximizers
to extreme points of the real convex hull.

## Paper and Lean correspondence

The library namespace is `BinaryViterbi`. The independent Challenge imports
only Mathlib and repeats the definitions in `Defs.lean` byte for byte. The
Solution imports the substantive proof library and restates all twelve target
headers verbatim. Its proof bodies contain no admissions or added axioms.
The Challenge contains twelve intentional proof placeholders.

| Paper claim | Lean declarations | Module |
| --- | --- | --- |
| Literal full binary tree, transition counts, real polytope | `Tree`, `Realizes`, `Supports`, `polytope` | `Defs` |
| Lemma 2.1: root-conditioned optimization is attained and bounds every labeling | `faceBest_correct`, `full_faceBest_correct` | `Dynamic` |
| Lemma 2.2: skeleton completion, root correction | `complete_nodes`, `complete_leaves`, `complete_faceBest` | `Dynamic` |
| Hinge identities and Lemma 3.1 | `hinge_bounds`, `hinge_sub_two`, `even_values`, `odd_values`, `saturated_odd` | `Gadgets` |
| Lemma 3.2: insulated gadgets | `gadget_values`, `gadget_nodes` | `Gadgets` |
| Lemma 3.3: assembly and parity correction | `comb_values`, `comb_rootedBest` | `Assembly` |
| Theorem 4.1: tree size and full support formula | `construction_size`, `support_formula`, `hingeSum_regime`, `regime_correct` | `Assembly`, `Vertices` |
| Lemma 4.2: exact profile and full-polytope exposure | `optimal_profile`, `face_unique`, `full_unique`, `maximizer_is_vertex` | `Vertices` |
| Theorem 1.1: arbitrarily many distinct extreme points | `many_vertices`, `binary_vertices_unbounded` | `Vertices` |

The `Ω(√n)` statement for the maximum over tree sizes at most `n` is an
elementary asymptotic consequence of the displayed exact size formula. No
separate Lean asymptotics theorem is claimed. Bibliographical background is
not asserted as a new formalized theorem. The exact target list is in
[`submission/targets.json`](submission/targets.json).

## Verification performed

The proof and its connection to the original model were independently reviewed
by a second AI agent. The manuscript was compared to the Lean declarations and
proof structure, and all six PDF pages were visually inspected. The pinned build, executable dependency audits and independent two-kernel comparison also pass; human peer review remains pending.

[`checks/verify.py`](checks/verify.py) independently builds the actual full
binary trees and optimizes over **all vertex labelings**, using integer counts
and exact rational arithmetic. It permits `1 → 1` transitions and uses the
finite penalty `−n`; it does not impose the favorable face. At tied optima it
tracks the componentwise minimum and maximum count, certifying uniqueness of
the exponent vector when they agree.

The saved [results](checks/results.json) contain 192 parameter checks for
`1 ≤ k ≤ 12`, including 90 unique-profile checks. The largest actual tree has
4,823 vertices. These finite computations check the construction and support
the proof; they do not establish its universal quantifiers.

The package checks synchronize definitions, compare all target statement
headers, scan proof sources for admissions and added axioms, validate v0.4
metadata, and verify every archived byte against its hash manifest.

## Reproduction

From this directory:

```sh
python3 checks/verify.py
python3 checks/check_package.py
python3 checks/package.py
python3 checks/check_package.py --archive
```

The mathematical check uses only the Python standard library. The package
check additionally uses `PyYAML` and `jsonschema`; the metadata schema is
included in `checks/schema/` for offline validation. To rebuild the paper:

```sh
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

Reproduce the executed formal checks:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The `python3 lean/scripts/sync_challenge_defs.py --check` synchronization check passes. Independent comparison was executed with `lake env lake comparator --config=palomar/BinaryViterbi/comparator.json` in an environment containing Comparator and its sandbox dependencies. Both the Lean default and NanoDa kernels accept all twelve targets. Comparator is not an added Lake dependency in this project. Lean is pinned to `v4.37.0-rc1`; the Mathlib manifest fixes revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The shipped audit enforces the standard dependency set across every library and Solution declaration.

## Prior work and scope

The source is N. Eriksson, *Toric ideals of homogeneous phylogenetic models*,
ISSAC 2004, [DOI](https://doi.org/10.1145/1005285.1005308),
[author PDF](https://www.nickeriksson.com/pdf/phylogenetic-paper.pdf), Section 3,
Conjecture 4. Its eight-vertex result concerns completely odd binary trees
with more than three vertices. E. H. Kuo's
[*Viterbi sequences and polytopes*](https://arxiv.org/abs/math/0401342) studies
the separate path case.

A refreshed repository and pull-request search found no earlier directory or
PR for this catalogue question. The literature search found no resolution of
the binary-tree conjecture; this is a search finding, not a guarantee of global
priority. [The research log](RESEARCH_LOG.md) records the search scope, routes
stopped without a result, and questions that remain open. This work does not
settle the quadratic-generation or Gröbner-basis questions in the same source.

## Submission package

The archive is [`submission/palomar-submission.zip`](submission/palomar-submission.zip).
It contains this complete question directory, with the Lake project at
`eriksson2004.5-binary-viterbi-unbounded/lean`. The independent Challenge,
Solution, Comparator configuration, and v0.4 metadata are under
`lean/palomar/BinaryViterbi/`. No submission has been made.

The reference layout is `fischer2025-perfect.3-fixing-taxon-extremum`; its
verification claims and automation provenance were not carried into this draft.

## Credits and license

The-Anh Vu-Le directed the research task. OpenAI Codex agents developed the
construction, manuscript, Lean proofs, independent mathematical
review, computations, and packaging. No human line-by-line review is claimed.
The metadata records this provenance without inferring model-version details.

Apache-2.0; see [LICENSE](LICENSE).
