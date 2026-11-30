# Audited implementation and its formal boundary

`algorithm.py` solves the joint-root optimization for two binary unrooted trees
on the same set of at least three distinct, single-copy taxa. It returns all
optimal-gene costs indexed by species-root edge, and one attaining pair of
rooted trees. No branch lengths are used.

## All directed species-side hulls

Root the gene tree at an existing internal vertex and list its leaves in DFS
order. For a nonempty selected leaf set `B`, traverse those leaves cyclically
in that order. Its tour length is twice the number of original edges in its
Steiner hull. To see this, fix an edge: the leaves on one side form an interval
in cyclic DFS order, so the selected tour crosses that edge exactly twice when
selected leaves occur on both sides, and otherwise never crosses it. Summing
over edges proves the identity. A singleton has hull length zero.

The distance oracle uses an Euler tour of the gene tree and a sparse RMQ table:
preprocessing takes `O(n log n)` work and space, and a subsequent leaf-distance
query takes `O(1)` work. It counts original gene-tree edges.

Root the species tree at an existing internal vertex. For each species subtree
maintain a sparse segment tree over the fixed gene DFS order. A segment stores
four quantities for the selected leaves: first leaf, last leaf, sum of distances
between successive leaves, and leaf count. It stores the same aggregate for
unselected leaves. Concatenation adds the child sums and one distance between
the left last and right first leaves. Empty selected intervals use their full
interval as the complement; its open-tour length is a prefix-sum query.

The two child species subtrees have disjoint selected leaves. Merge their
segment trees destructively. Empty nodes return the other subtree. Each merge
of nonempty nodes recurses into the two children and discards one root node.
Thus the number of overlapping calls is at most the number of nodes initially
allocated. Every singleton allocates at most `ceil(log2 n)+1` nodes, so total
merge work is `O(n log n)`. Taking both selected and complement aggregates
before merging into the parent supplies both directed sides of every species
edge. No quadratic collection of explicit leaf subsets is constructed.

The Lean `Segment` model verifies union membership and the finite potential
bound

```
mergeCalls(a,b) + 2 nodes(merge(a,b)) <= 2(nodes(a)+nodes(b)) + 1.
```

For a binary merge schedule it also verifies the explicit bound
`totalCalls+1 <= 2n(h+1)+n`. The Python traversal includes some extra empty-start
calls at species vertices, contributing only linear work. It uses intervals of
length `n`, while the Lean segment specification uses a padded binary universe
of height `h`. These are related designs, not a formally proved refinement.

## Root scan and witness recovery

For a directed species side `A`, let `B` be the opposite side. Its weight is

```
weight(A) = geneHull(B) - 2*|B| + 2.
```

The verified reconciliation theorem identifies the sum of these weights as
the minimum extra-lineage score for a species root. Compute one score by a
traversal. Across a species vertex with three leaf regions `A,B,C`, moving the
root from the C-side edge to the A-side edge changes it by

```
weight(B union C) - weight(A union B).
```

Consequently all root scores follow in one linear scan. After choosing a
minimum species root, color gene leaves by its two species-root sides. A linear
directed-component count computes where each color occurs. Scan gene edges for
a root at which each color's LCA is at depth at most one. The formally proved
two-color existence and monotonicity argument shows that this root attains every
proper species-clade minimum simultaneously.

Combining preprocessing, sparse merges, and both scans gives the audited
`O(n log n)` time and space design under the conventional unit-cost word-RAM
model. Its entire Python implementation, the RMQ oracle, the DFS cyclic-tour
identity, and the whole-program complexity claim are **not Lean-verified**.
The paper makes only the seven listed formal theorem claims. A proof of full
implementation refinement remains future work.

## Independent exact tests

`checks/verify.py` enumerates rooted binary trees directly, groups them by their
unrooted split sets, and evaluates their ordinary recursive clade-cover costs.
It independently constructs the underlying graphs and checks the proposed
algorithm against all possible pairs of rootings. No simulation or floating
point arithmetic is used.

| Taxa | Unrooted trees | All tree pairs | Rooted-species optima | Hull checks |
|---:|---:|---:|---:|---:|
| 3 | 1 | 1 | 3 | 6 |
| 4 | 3 | 9 | 45 | 42 |
| 5 | 15 | 225 | 1,575 | 450 |
| 6 | 105 | 11,025 | 99,225 | 6,510 |

For every species root the test also checks that the returned two-color gene
root attains the literal optimum, not just that the computed numerical minimum
agrees. Assertions check the actual allocation/merge accounting.

## A failed shortcut

It is false that some optimal joint rooting always uses the same pendant taxon
in both trees. Take

```
G = (((a,b),(c,d)),((e,f),(g,h)))
S = (((a,c),(b,d)),((e,g),(f,h)))
```

Direct enumeration gives an optimum of **4** at central roots. All eight
common-pendant root choices have cost **5**. This example is included in the
exact checker and as the public CLI example. It is a computational observation,
not a Lean theorem or an unbounded impossibility result.

## Remaining work

The requested linear-time algorithm remains open. The current code assumes
complete single-copy binary inputs. The formal hull/reconciliation statements
already permit repeated gene labels with full species coverage, but the program
does not yet implement that extension. Missing taxa require revisiting the
root-split existence argument and the objective convention on absent branches.
