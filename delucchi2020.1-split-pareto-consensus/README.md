# Associative split-Pareto consensus for rooted phylogenetic trees

This directory gives an affirmative answer to the **associative-stability branch** of
`delucchi2020.1`, the first future direction in Delucchi, Hoessly and Paolini,
[2020, Section 3](https://doi.org/10.1093/sysbio/syz071). For every finite nonempty
taxon set, it constructs a regular consensus method on all rooted phylogenetic
trees that preserves exactly the edge splits common to the inputs. Arbitrary
nonempty batches can be aggregated independently and merged without changing the
result. The construction includes unresolved trees and preserves unanimity on the
entire rooted tree, including its root placement.

The [paper](docs/paper.pdf) proves the result and the stronger laws below. The
[Lean source](lean/SplitConsensus) contains complete proof drafts and a
[Palomar package](lean/palomar/SplitConsensus) with 16 matched targets. **Lean,
kernel axiom audits, Comparator and NanoDa have not been run.** Source review and
independent finite checks passed; no kernel verification or Palomar submission is
claimed.

## The construction

Represent a rooted tree by its hierarchy of clusters: a laminar family containing
the full taxon set and all singletons, and excluding the empty set. This is the
representation used in the original paper. If the taxon set is `X`, write `Aᶜ` for
`X \ A`. An ordinary edge split `A | Aᶜ` is present when either side is a cluster;
no outgroup is added and the orientation need not agree across inputs.

For a nonempty profile of hierarchies, retain a cluster `A` precisely when:

- every input contains `A`; or
- `2|A| ≤ |X|`, at least one input contains `A`, and every input contains either
  `A` or `Aᶜ`.

Both halves of a balanced split satisfy the size condition. The rule therefore
needs no distinguished taxon or arbitrary choice of orientation.

Two small sides of compatible splits are laminar. The only potentially difficult
case is `A ∪ B = X`; the size bounds then force `A ∩ B` to be empty. Any unanimous
cluster is compatible with a retained cluster because both occur together in an
input. These facts prove that the output is a rooted tree. A common split always
survives: a small side is retained if it occurs anywhere, and otherwise its
complement is unanimous.

For small clusters, the rule uses existential occurrence and universal split
support; for large clusters, it uses universal occurrence. Since split support
in a consensus is exactly intersection of input split support, these conditions
flatten over arbitrary nonempty batches. This proves the full aggregation law.

## Results and formal coverage

| Result | Paper | Main Lean declarations |
| --- | --- | --- |
| Genuine rooted-tree output; unanimous clusters retained; no invented clusters | Lemma 2.2 | `consensus_is_tree`, `unanimous_cluster`, `no_invented_cluster` |
| Exactly the common ordinary edge splits | Lemma 2.3 | `cut_support_consensus`, `exact_splits` |
| Unanimity, anonymity, repetition invariance and taxon neutrality | Theorem 1.1 | `consensus_unanimity`, `consensus_reindex`, `consensus_neutrality` |
| Monotonicity under refinement of all inputs | Theorem 1.1 | `consensus_monotone` |
| Arbitrary nonempty batching and incremental updates | Theorem 1.1 | `consensus_batching`, `consensus_append`, `pair_associative` |
| Equivariant partial order with the binary consensus as meet | Corollary 3.1 | `consensus_le_refl`, `consensus_le_antisymm`, `consensus_le_trans`, `pair_is_glb` |
| Explicit opposite-rooting, rooted-triple and extension boundaries | Proposition 5.1 | `opposite_rootings_example`, `rooted_triple_boundary`, `extension_boundary` |

The formal definitions are actual finite clusters, laminar families, complements,
taxon bijections and restrictions. Tree validity is proved from the formula, not
assumed as a property of the output. Indexed batching allows unequal batch sizes.
The hierarchy representation is the explicitly cited representation in the
original paper; its graph equivalence is not re-proved. Parsing, the elementary
`2n − 1` hierarchy-size bound, and bit-operation costs remain paper-level and
implementation-level statements rather than Lean cost semantics.

The 16 selected statements are declared in
[Challenge.lean](lean/palomar/SplitConsensus/Challenge.lean), which imports only
Mathlib. Its definitions are copied byte-for-byte from
[Defs.lean](lean/SplitConsensus/Defs.lean).
[Solution.lean](lean/palomar/SplitConsensus/Solution.lean) imports the actual
proof library and restates those statements exactly. The only proof admissions
are the 16 intentional Challenge placeholders. The library and Solution contain
no admissions, added axioms, `native_decide` or unsafe declarations. Finite example
proofs use ordinary `decide`; their Lean execution resources are unmeasured.

## Algorithm

The reference implementation takes unweighted rooted Newick trees with plain,
unique taxon labels and a common taxon set:

```sh
python3 consensus.py '((a,b),c,d);' '(a,b,(c,d));'
```

The output includes the Newick tree `((a,b),(c,d));` and its cluster list. Strict
rooted consensus would lose both nontrivial clusters in this example.

[`consensus.py`](consensus.py) counts cluster occurrences and split support, with
split keys deduplicated within each input. The function
`incremental_consensus_masks` keeps only the current hierarchy and merges each new
tree. With `n` taxa, that hierarchy occupies `O(n²)` bits. A straightforward
deterministic sorted-key update uses `O(n² log n)` bit operations, and naive
inclusion-tree reconstruction uses `O(n³)` bit operations. These are conservative
bounds, not optimality claims; the supplied implementation uses Python dictionaries.

## Exact scope

The construction answers the associative branch of the original direction. It
does not preserve every common rooted triple. For example, `((1,2),3,4)` and
`((1,2,4),3)` both display the rooted triple `12 | 3`, while their consensus here is
the star.

It also fails extension stability for ordinary splits. On five taxa,
`((1,2),3,4,5)` and `((1,2,5),3,4)` have star consensus. Restricting each input to
taxa `1,2,3,4` gives `((1,2),3,4)`, whose unanimous consensus retains `12 | 34`;
restricting the five-taxon consensus gives the four-taxon star. This is a failure
of this particular construction, not a nonexistence theorem for every method.
The extension-stability existence question remains open in this package.

## Verification and reproduction

[`checks/verify.py`](checks/verify.py) independently enumerates rooted trees from
partitions of their child leaf sets. It finds `1, 1, 4, 26, 236` trees on one
through five labelled taxa and checks:

- all **56,390 ordered pairs** for tree validity, exact splits, the cluster
  sandwich, commutativity and idempotence;
- all **13,161,898 triples** for associativity and equality with direct
  three-input aggregation;
- **112,778** taxon-permutation-generator comparisons;
- **311,532** refinement comparisons;
- the three boundary examples and the Newick implementation.

The recorded output is [verification.json](checks/verification.json). These
finite checks supplement the uniform proof. The independent parent agent reviewed
the mathematics, all Lean modules, relevant Mathlib APIs, implementation and
paper. All six PDF pages passed visual review. The scope and prior-work review
are recorded in [SOURCE_AUDIT.md](docs/SOURCE_AUDIT.md).

The following checks were run successfully and do not invoke Lean:

```sh
python3 checks/verify.py
python3 checks/source_audit.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The static source audit checks the independent definition copy, all 16 three-way
Challenge/Solution/library signatures, imports, target names and proof holes.
The registry metadata also passed the official v0.4 JSON-schema validation.

For a future compilation and submission review, the project is pinned to Lean and
Mathlib `v4.37.0-rc1`, with the dependency manifest included. These commands are
provided for that review and **have not been executed for this package**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SplitConsensus/comparator.json
```

A Palomar submission uses
`delucchi2020.1-split-pareto-consensus/lean` as the project path and the
[comparator configuration](lean/palomar/SplitConsensus/comparator.json).
[formalization.yaml](lean/palomar/SplitConsensus/formalization.yaml) records
provenance, scope, alignment and the uncompiled status. No submission has been made.

To rebuild the manuscript, run `pdflatex paper.tex` twice in `docs/`.

## Layout and sources

| Path | Contents |
| --- | --- |
| `docs/paper.tex`, `docs/paper.pdf` | Self-contained six-page manuscript |
| `docs/SOURCE_AUDIT.md` | Source interpretation, prior-work screen and proof boundaries |
| `lean/SplitConsensus/Defs.lean` | Exact hierarchies, consensus, transport, restriction and example definitions |
| `lean/SplitConsensus/Core.lean` | Small-side lemma, closure and exact split theorem |
| `lean/SplitConsensus/Laws.lean` | Regularity, batching, monotonicity and semilattice |
| `lean/SplitConsensus/Examples.lean` | Literal finite examples and their proofs |
| `lean/palomar/SplitConsensus/` | Independent Challenge, Solution, Comparator and registry metadata |
| `lean/scripts/` | Definition synchronization and future axiom-audit commands |
| `consensus.py`, `checks/` | Algorithm, independent exhaustive replay and source checks |

The main sources are Delucchi, Hoessly and Paolini,
[2020](https://doi.org/10.1093/sysbio/syz071), and Fischer and Hendriksen,
[2025](https://doi.org/10.1016/j.dam.2025.02.007),
[author version](https://arxiv.org/abs/2102.04502). The latter supplies credited
background on refinement and non-contradiction; its construction differs from the
present split-preserving root-orientation rule. No matching result was located in
the screened sources or repository history; priority remains subject to further
review.

The-Anh Vu-Le directed the work. OpenAI Codex prepared the construction, proof
drafts, implementation and manuscript, with a separate agent reviewing the result.
Human peer review is pending. Apache-2.0, under the repository [license](../LICENSE).
