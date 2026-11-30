# Prime compatible edge ideals for multiplicity-free phylogenetic models

**Question:** `casanellas2011.1` · **Result status:** **Partial** · **Lean status:** source-reviewed proof-script draft, **uncompiled**.

For every equivariant phylogenetic model whose state permutation representation is multiplicity-free, the sum of thin-flattening edge ideals for any compatible split system is **prime**, hence radical. This covers every regular finite-abelian model, Kimura three-parameter, Kimura two-parameter, and Jukes–Cantor DNA. Arbitrary trees, vertex arities, and contractions of unused splits are included.

The original question allows larger representation multiplicities. Those cases remain outside this argument, apart from the ordinary general Markov case already covered by published/preprint tree-tensor-network work. The ideal here is the sum of edge ideals; it can be smaller than the full phylogenetic model ideal. We work with the affine cone.

The algebraic argument is a scoped application of established semisimple decomposition and Sullivant's toric fiber products, explicitly credited in the paper. The contribution developed here is the detailed application, an elementary uniform exchange proof with a certificate bound, its source-reviewed Lean draft, and a usable exact algorithm. No claim of priority for the general toric-fiber-product or Markov-basis machinery is made.

## Main constructive result

Let a legal configuration assign local cells to the vertices of a finite rooted tree. A cell records its incoming colour, ordered outgoing colours, and any local labels or fusion-basis indices. Adjacent cells must match their shared colour. Local admissibility may be arbitrary and depend on the vertex.

Two degree-`d` tables on `v` vertices have equal vertex-cell marginals **if and only if** a free initial row permutation followed by at most

\[
(v-1)\max\{d-1,0\}
\]

two-row whole-subtree exchanges transforms one table into the other. Every exchange has equal incoming colours on the two rows. The proof includes degree zero, repeated cells, arbitrary arities, and additional fusion indices.

For regular abelian models, the paper and Lean draft also prove the exact correspondence between leaf labels and legal flows: internal colours are uniquely determined subtree sums, and root colour zero is equivalent to total leaf-label sum zero.

In a coherent fusion basis, multiplicity-free edge minors are precisely these exchanges. Unsupported colours contribute coordinate-zero equations. Compatibility ensures that eliminating them removes entire rows or columns of each remaining block. Equal marginal fibres are therefore connected by the edge minors, which generate the kernel of a monomial map into a polynomial domain. This gives primeness.

## Deliverables

| Path | Contents |
| --- | --- |
| [`docs/paper.pdf`](docs/paper.pdf), [`docs/paper.tex`](docs/paper.tex) | Seven-page research draft and source |
| [`docs/PRIOR_WORK.md`](docs/PRIOR_WORK.md) | Primary sources, searches, literature credit, scope |
| [`docs/SELECTION_AUDIT.md`](docs/SELECTION_AUDIT.md) | Repository-wide candidate selection and PR exclusions |
| [`docs/VERIFICATION.md`](docs/VERIFICATION.md) | Executed checks and explicit formalization boundary |
| [`lean/CompatibleEdges/`](lean/CompatibleEdges/) | Six proof modules and exact paper correspondence |
| [`lean/palomar/CompatibleEdges/`](lean/palomar/CompatibleEdges/) | Independent Challenge/Solution, comparator, v0.4 metadata |
| [`checks/certify.py`](checks/certify.py) | Exact certificate constructor and independent replay checker |
| [`checks/verify.py`](checks/verify.py), [`checks/verification.json`](checks/verification.json) | Independent exhaustive fibre graphs and recorded results |
| [`submission.zip`](submission.zip), [`SHA256SUMS`](SHA256SUMS) | Submission bundle and per-file integrity manifest |

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`. No external submission has been made.

## Run the algorithm and checks

Python 3.10 or later suffices for the algorithm and exact finite checks; they use only the standard library. From this directory:

```sh
python checks/certify.py checks/example-cfn.json
python checks/verify.py
python lean/scripts/sync_interfaces.py --check
python checks/build_submission.py
```

The included example certifies the CFN quartet exchange

\[
q_{0000}q_{1111}-q_{0011}q_{1100}.
\]

Its certificate consists of one exchange across the unique interior edge. The JSON format provides `parents`, `source`, and `target`; vertices are ordered with parents before children, and each cell is `[incoming, outgoing_list, payload]`. The program checks tree shape, arity, edge-colour matching, the complete vertex-cell histograms, and the replayed certificate. Model-specific local admissibility is an input contract: input cells must belong to their permitted local domains. Exchanges preserve those domains because they move a cell only between rows at the same vertex. The actual group/fusion test generators check those domain conditions separately.

Histogram comparison uses expected `O(d v)` hash operations. The simple constructor uses `O(d² v + d v²)` local-cell operations and outputs at most the displayed number of moves. This is an algorithm for already expanded local-coordinate tables, not a claim of polynomial complexity in the number of taxa for enumerating all coordinates.

The final finite run passed **23 cases**, covering **26,545 tables**, **52,656 exchanges**, and **19,521 marginal fibres**. All **26,545** certificates replayed, including **7,024** nontrivial ones. Tests include actual abelian flows and actual `S₄`/JC69 and dihedral/K2P fusion multiplicities. Finite checks verify the implementation; the uniform mathematical statement rests on the proof.

## Exact formal scope

| Paper statement | Lean declaration |
| --- | --- |
| Lemma 2.1: counts and row matching | `sameRows_iff_counts` |
| Theorem 2.2: leaf-data correspondence | `flow_leaf_correspondence` |
| Corollary 2.3: root sum | `flow_root_sum`, `zero_root_iff_total` |
| Lemma 3.1: colour-preserving permutations | `colored_factorization_card` (with the support bound in `colored_factorization`) |
| Lemma 3.2: exchange soundness | `exchange_sound` |
| Theorem 3.3: marginal/certificate equivalence | `tree_margin_iff_certificate` |
| Corollary 3.4: actual zero-sum Fourier tables | `flow_fiber_certificate` |

Every numbered combinatorial statement has a full proof script. The representation-theoretic fusion-basis construction, the algebraic kernel/primeness argument, and the runtime analysis are paper-level arguments, **not Lean theorems in this package**. Thus the draft formalization covers the combinatorial core and actual abelian-flow interpretation; it does not claim a kernel-checked formal proof of the whole algebraic application.

Lean is pinned to `v4.37.0-rc1`, Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with transitive revisions in `lake-manifest.json`. The independent Challenge contains eight intentional target holes; the copied full Solution and proof library contain no admissions or custom axioms. The interface checker verifies definitions, declaration contexts and signatures, copied proofs, dependency pins, and metadata schema at source level.

**Not run:** Lean compilation/elaboration, kernel checking, runtime axiom audit, Palomar Comparator, and NanoDa. Their prospective commands/configuration are included. No Palomar acceptance or kernel verification is asserted.

## Literature and remaining work

The source is Casanellas–Fernández-Sánchez, *Relevant phylogenetic invariants of evolutionary models* (2011), [Question 4.9](https://arxiv.org/pdf/0912.1957). The toric generating-set mechanism is [Sullivant (2007), Corollary 2.10](https://arxiv.org/pdf/math/0602052). [Hoşten et al. (2026)](https://arxiv.org/abs/2608.19071) cover ordinary tree tensor networks and therefore the general Markov specialization; that result is credited as existing literature, not claimed here.

The repository search found no prior approach to this question in the audited PRs or main tree. Nearby questions already approached were excluded. The literature search found the original question and the applicable established machinery, but no explicit later statement resolving the multiplicity-free equivariant case. This is a bounded search report, not a guarantee of novelty. Full details and reproducible search terms are in the audit documents.

The principal remaining mathematical direction is the nontrivial-symmetry case with thin-block ranks greater than one, including strand-symmetric models. A further formalization would implement semisimple fusion bases and the monomial-kernel/ideal bridge. Those extensions are not silently assumed by the current claims.

Prepared as an AI-assisted research draft for repository review. No human coauthorship or original-author endorsement is asserted.
