# Reading the proof map

The [declaration index](FORMALIZATION.md) uses labels from the
[manuscript](paper.tex). Each definition and theorem statement is shared
by the standalone contract and solution.

## Single-copy kernel

The clade deficit controls the strict consensus. The shape identities use
the clade and leaf counts of that consensus. Graft additivity concerns
literal disjoint joins. The product optimum theorem concerns supplied
local candidate spaces. [Published consensus decomposition](RESEARCH.md)
and the tree assembly argument identify those spaces with the relevant
global resolutions. Bellman inequalities certify an attaining witness.
The arithmetic bound uses the ternary assignment count and the
superadditivity of exponential weights on positive deficits.

## Repeated copies

A gene need not satisfy `Valid`. Its sets of distinct labels can overlap
between children. `lineages` counts maximal subtrees by a recursive cut.
`representative_exists` chooses a valid tree before any species tree or
clade is specified. `representative_cost` reserves the terminal charge.
`profile_frontiers` places the choice of anchor after the species tree
but before the quantifier over its clades. `induced_leaf` and
`induced_join` compute costs on projections with suppressed unary vertices.
The tests use explicit restriction and LCA path lengths.

## Limits

The literal triplet calculation supports the score-preserving reduction.
The complexity classes, shape enumeration, cost of traversing DP states
and Python execution are external to the proof.
