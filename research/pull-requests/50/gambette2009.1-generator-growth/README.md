# The logarithmic growth of level-k network generators

For the **original unlabelled directed multigraph generators** of Gambette, Berry
and Paul (2009), this research draft proves the finite bounds

\[
k!\leq 8g_k\quad(k\geq2),\qquad g_k\leq(256k)^k\quad(k\geq1).
\]

The standard Stirling deduction is `log g_k = k log k + O(k)`. Thus the coefficient
of `k log k` is settled within the draft's proof. The exponential factor and exact
enumeration remain open here. This is **partial progress** on catalogue question
[`gambette2009.1`](https://doi.org/10.1007/978-3-642-02441-2_26), whose original
bounds were `2^(k−1) ≤ g_k < (k!)²50^k` (§2.3). The new bounds improve the asymptotic
scales; they need not improve the numerical bounds at small `k`.

The [paper](docs/paper.pdf), [TeX source](docs/paper.tex), [Lean project](lean/), and
[Palomar package](lean/palomar/GeneratorGrowth/) accompany the result. The finite
theorems have complete Lean draft proof terms and received manual mathematical
and source-model reviews by separate agents. **Lean compilation, kernel checking,
the axiom audit, and Comparator have not been run.** Elaboration repairs may
remain. The unnumbered logarithmic deduction is outside the Lean target scope.

## Source model

A generator is a finite rooted DAG with parallel arcs permitted, root degree
`(0,2)`, other degree pairs `(1,2)`, `(2,0)`, `(2,1)`, or `(1,0)`, exactly `k`
indegree-two vertices, and an underlying undirected graph connected after deletion
of any vertex. These are the biconnected strict level-`k` networks in
[Definition 2.1 of the source](https://igm.univ-mlv.fr/~gambette/2009GambetteBerryPaulGenerators.pdf).
The original ordinary-leaf option `(1,0)` is included in the definitions and
proved impossible in a generator. The two-vertex double-arc level-one generator
is admitted. The root label varies over the vertex set.

The canonical Lean definitions use multiplicity matrices `V → V → Fin 3`, with
actual degree sums, strict topological ranks, deleted-vertex walks, and a quotient
by multiplicity-preserving vertex bijections. No graph-counting theorem or
encoding validity condition is assumed. A proved size bound `|V| < 3k` justifies
the finite sum over possible vertex cardinalities defining `g`.

## Why the bounds hold

**Lower bound.** Join two directed caterpillars below a new root. Match their `k`
tips by a permutation and identify each matched pair as a hybrid sink. Every
deletion leaves the underlying graph connected. Removing the sinks from an
isomorphism exposes two directed stems, which can only be preserved or exchanged.
The only remaining attachment symmetries swap the two terminal tips on either
side. Therefore every isomorphism fibre has at most `2 × 2 × 2 = 8` permutations.
The code proves this for uncoloured graph isomorphisms and transports the resulting
quotient classes into the actual source count.

**Upper bound.** Order outgoing arcs using two optional target slots per vertex,
allowing repeated targets for parallel arcs. A rooted ordered graph has no
nonidentity vertex automorphism: fixing the root fixes each slot target, and
every vertex is reached from the root. Thus each ordered isomorphism class has
`n!` distinct labellings. For each of `4^n` vertex-type assignments, the target
function on outgoing ports has prescribed incoming fibre sizes. It lifts to an
actual bijection of ports, so there are at most `m!` such functions. This gives
`g_(n,k) n! ≤ 4^n (n+k−1)!`. The degree bound and a finite factorial-tail estimate
then give `(256k)^k`.

The two-tree construction and its automorphism interpretation are established
tanglegram ideas. The port argument is configuration counting. The draft credits
these methods and claims the explicit source-model sandwich, without asserting
that the logarithmic conclusion has not previously been derived elsewhere.
See the [source and novelty audit](docs/source-audit.md).

The [manual review record](REVIEW.md) lists the independent reviews and checks actually run.

## Exact paper–Lean correspondence

| Paper | Lean declaration(s) | Module |
| --- | --- | --- |
| Theorem 1.1 | `generator_sandwich` | `Lower` |
| Lemma 2.1 | `source_dimensions` | `Graphs` |
| Lemma 3.1 | `source_ordering` | `Ordered` |
| Lemma 3.2 | `ordered_rigidity` | `Ordered` |
| Lemma 3.3 | `assignment_realization`, `assignment_count` | `FiniteCounting` |
| Proposition 3.4 | `source_count_by_vertices` | `Ports` |
| Theorem 3.5 | `generator_upper` | `Ports` |
| Proposition 4.1 | `matching_source_good` | `Caterpillars` |
| Lemma 4.2 | `matching_iso_variants`, `variants_card` | `MatchingIso` |
| Theorem 4.3 | `generator_lower` | `Lower` |

All twelve declarations are Palomar targets. Additional library proofs establish
the source quotient's invariance under vertex-universe bijections, the actual
source-to-ordered surjection, the free labelling bound, degree calculations,
biconnectivity walks, and the chain/sink recovery from arbitrary isomorphisms.

```lean
theorem generator_sandwich (k : ℕ) (hk : 2 ≤ k) :
    k.factorial ≤ 8 * g k ∧ g k ≤ (256 * k) ^ k
```

The [Challenge](lean/palomar/GeneratorGrowth/Challenge.lean) imports only Mathlib
and independently copies the canonical definitions. It contains twelve deliberate
target holes. The [Solution](lean/palomar/GeneratorGrowth/Solution.lean) imports the
proof library and states the same theorem types. No library or Solution proof
contains an intended hole, a custom axiom, or `native_decide`. This is a source
audit finding, not a claim about a successful kernel build.

## Checks performed

The [independent Python checker](checks/check_generators.py) uses only the standard
library and implements generic directed multiplicity-matrix isomorphism. It does
not use the eight-variant criterion as its isomorphism decision procedure.

| Reticulations `k` | All permutations checked | Constructed isomorphism classes | Largest fibre |
| ---: | ---: | ---: | ---: |
| 2 | 2 | 1 | 2 |
| 3 | 6 | 2 | 4 |
| 4 | 24 | 6 | 8 |
| 5 | 120 | 23 | 8 |
| 6 | 720 | 115 | 8 |

For every graph, it checks degrees, acyclicity, and connectivity after each vertex
deletion. It verifies every within-fibre isomorphism and every pair of distinct
representatives. These are counts of the constructed subfamily. Separately, an
exhaustive search over all source topological multiplicity matrices for `k=1,2`
recovers `g_1=1` and `g_2=4`. Results are saved in [results.json](checks/results.json).

```sh
python3 checks/check_generators.py
python3 lean/scripts/check_package.py
```

The package checker compares canonical definitions byte for byte, compares all
twelve theorem headers across library/Challenge/Solution, checks the hole boundary,
and validates the metadata against the included v0.4 schema. These static checks
do not elaborate Lean or execute Comparator.

## Palomar submission files

Use `gambette2009.1-generator-growth/lean` as the project path. The project pins
Lean and Mathlib at `v4.37.0-rc1` and includes the dependency manifest, independent
Challenge, Solution, Comparator configuration, v0.4 metadata, and an axiom-audit
script. The metadata records the uncompiled status and excludes the unformalized
Stirling deduction from the formal scope.

The following commands are supplied for a future verification run and were
**not executed** in preparing this package:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/GeneratorGrowth/comparator.json
```

## What remains

The explicit sandwich determines the logarithmic leading term, but leaves an
exponential gap. In particular it does not determine a constant `c` with
`g_k = (ck)^k exp(o(k))`, or an asymptotic equivalent. A broader tanglegram family
could strengthen the lower constant. Counting unordered incoming and outgoing
ports more sharply may improve the upper constant. Neither refinement is claimed
as part of the present finite Lean result. Specialist novelty review and actual
Lean/Comparator verification remain outstanding.
