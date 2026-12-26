# Literal question, prior results and verification

Review date: December 1, 2026. The target-specific tour certificate and
exact two-assignment star algorithm remain **Claimed**. The published
program, star vertices, optimal leaf ordering and assignment theory are
credited background; formal verification does not make a new contribution
published literature.

## Source scope and guarantee

[Altschul and Lipman (1989)](https://doi.org/10.1137/0149012), Section 7,
p. 204, ask whether weights can be chosen heuristically to avoid solving
the circular program while retaining a good upper bound on a pairwise
projection. Equations (7)–(16) specify the original pair costs C_p,
nonnegative weights, positive target weight, and capacity at every tree
edge. The package uses exactly that fractional objective and those paths.
Source PDF SHA-256:
`290d94749bcfe4b014d063a5190bc81bdd81aeb608f1dbf6c7a32a1666519d00`.

The source does not demand a universal approximation factor. The supplied
heuristic gives a feasible target-adjacent compatible tour on every tree,
a quantified additive gap and exactness under tightness, plus the best
such constrained tour on binary trees. It avoids circular optimization.
On stars the stronger two-assignment method solves the original weight
program exactly. Thus it answers the literal heuristic request with a
stated certificate, without asserting empirical runtime superiority to
simplex or a fixed approximation ratio on all instances.

The incumbent tree-alignment edge costs y_e provide a witness with
nonnegative entries, sum Y<=U, and path distances d_p>=C_p. They are genuine
original-model data. Any such witness certifies d_q<=B*, where B* is the
best weight objective. The tour bound minus d_q is the explicit gap
certificate. This lower bound concerns B*, not the actual projected cost
of a chosen optimal tree alignment. If only a numerical guessed U is
provided, validity still needs the original upper-bound assumption;
the additional computable gap certificate uses a witnessing edge budget.
A loose incumbent or large off-target discrepancies can give a loose
tour certificate. No bound on those discrepancies is silently assumed.

## What is prior and what is claimed

The original paper’s Section 8 Lemma 1 proves that star vertices have weights
0,1/2,1; its Theorem 1 classifies candidate optimal cycle graphs. The present
algorithm uses that published half-integrality to reduce the distinguished
weight to 1 or 1/2. It does not claim the vertex classification as new.

[Bar-Joseph, Gifford and Jaakkola (2001)](https://people.csail.mit.edu/tommi/papers/BarGifJaa-ismb01.pdf),
pp. S23–S24, give the endpoint recurrence that combines optimal child orders
with their bridge score, with O(n^4) time and O(n^2) stored entries. The
binary-tour routine specializes this published recurrence by fixing the
closing target pair. Optimal leaf ordering itself is prior work.

[Jonker and Volgenant (1987)](https://doi.org/10.1007/BF02278710)
provide classical shortest-augmenting-path assignment background; their
primary paper was read in a published-paper copy. The companion uses a
simple primal-dual Hungarian implementation of that general cubic method,
not every initialization improvement of LAPJV. Assignment integrality is
a standard input: any doubly stochastic matrix is a convex combination
of permutation matrices. It and finite-polytope vertex decomposition are
cited paper/background facts outside the Lean core.

The claimed combination is the target-specific tree-tour quality
certificate and the exact star reduction to two ordinary assignments.
A feasible off-target star weighting gives a symmetric directed flow with
capacities 2(1-r) on target leaves and 2 elsewhere. Opposite-side copies
turn it into a fractional assignment. Conversely symmetrizing an optimal
assignment gives feasible star weights with exactly one quarter of its
reward. Filler edges on equal or target leaves have zero reward; allowed
costs are nonnegative as in the source’s distance model. Thus completing
unused capacities cannot reduce the objective. Both target-weight cases
can be strictly necessary, as the two alignment examples demonstrate.

Screening covered the original circular program, target-weight heuristics,
star/fractional matching and constrained leaf tours. No complete prior
publication of this target-specific certificate and two-assignment
reduction was located in that bounded search. This does not establish
priority. The question-path map attaches altschul1989-stars.3 to PR 552 only;
its raw/canonical packages are provenance copies of one contribution.
Other sequence-reweighting or alignment approximation problems are distinct.

## Original targets and formal boundary

All 10 original theorem headers, mathematical definitions, Challenge,
Solution and Comparator configuration are preserved. The only proof repair
reorients scalar division and both finite-sum rewrites inside copy_reward.
It follows the same original double-cover reward calculation. The source
hashes and statement review are recorded in `checks/signature-fidelity.json`.

| Manuscript | Original configured targets |
|---|---|
| Path accounting and lower certificate | count_edges, feasible_lower |
| Theorem 1, additive gap, tightness and robustness | tour_gap, tour_exact, tour_accuracy |
| Theorem 2, fixed-endpoint maximum concatenation | endpoint_join |
| Theorem 3, vertex ratio and double-cover algebra | vertex_ratio, copy_capacity, copy_reward, better_assignment |

These are generic finite-set, maximum and ratio statements. Concrete
leaf-labelled trees, compatible cyclic tours, the exactly-two-crossings
property, the complete constrained-order dynamic program, star-vertex
half-integrality, convex vertex decomposition and bipartite assignment
integrality are established or cited in the manuscript. The formal
tour_gap/tour_exact targets take the explicit twice-counting identity as
an assumption; the paper proves why actual compatible tours supply it.
Likewise endpoint_join proves concatenation of fixed endpoint maxima,
not the complete tree recurrence; vertex_ratio proves the convex-mixture
ratio inequality, not the polytope’s vertex theorem. The full algorithms,
Python refinement and complexity counts are outside Lean. This is an
explicit coverage boundary, not hidden formal trust in an algorithm oracle.

The basic feasible tour works on multifurcating trees. The executable
tree_tour routine optimizes on unrooted binary trees only; the generic
all-tree depth-first construction is described in the paper. Pair scores
are symmetric unordered-pair costs, and returned assignment weights may
be quarter-integral convex combinations; feasibility and reward, rather
than vertex status of the returned vector, are what the reduction needs.
The costs and runtime counts use exact arithmetic operations, not a bit
complexity bound on arbitrary fractions.

## Executed verification

Pins are Lean 4.37.0-rc1 and Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The full build, all 10
exact-target axiom checks and Comparator pass using NanoDa and Lean default
kernels. The enforcing `import all` audit checks 32 library/Solution
declarations, including private/generated helpers, allowing only
`propext`, `Quot.sound` and `Classical.choice`. Challenge alone contains 10
intentional placeholders. Actual log hashes appear in
`checks/kernel-verification.json`. The audit’s dependency table is retained
in `checks/proof-routes.tsv`, using a dash for an empty field.

The independent checker exhausts 180 small star objectives over feasible
half-integral candidates and 105 target-constrained binary-tree tour
problems. Both strict Hamming/gap-penalty alignment examples pass. These
finite checks corroborate the algorithms; the unbounded correctness
arguments are those in the manuscript. Static checks validate all 10
Challenge/Solution/library signatures, shared definitions, exact pins,
source hashes, admission exclusion and the official v0.4 metadata schema.
The deterministic archive checks every payload byte, SHA-256 and CRC.
No human peer review or external registry acceptance is represented.
