# Hardness questions: selection and research record

Prepared November 29, 2026. The supplied `random-notes` repository reference
resolves to this repository; the active catalogue is [questions.tsv](../../questions.tsv).

## Priorities and outcomes

| Priority | Question | Reason for choosing it | Outcome |
| --- | --- | --- | --- |
| 1 | **dcm2.2 (1999)**, also **wu2008.2 (2009)** | Old, central algorithmic question; a bounded-degree classification would rule in or rule out a broad refinement strategy. | Exact all-budget reduction verified. Degree-four refinement is NP-complete by standard MAX-2-SAT hardness, even with balanced binary characters within Hamming distance four of a common background. A verified exact optimizer establishes the sharp radius-three/radius-four boundary on the same tree family. |
| 2 | **ng2000.2 (2000)** | Old question with a precise frequency restriction and a tractable exact tree construction. | Verified partial answer: polynomial padding preserves hardness for any fixed positive-power frequency bound on one reference. The logarithmic-to-positive-power gap remains open. |
| 3 | **chindelevitch2006.1 (2006)** | Long-standing binary-tree unit-cost hardness question with practical ancestral-reconstruction relevance. | Parked after identifying the obstruction to the natural star-to-binary reduction. No hardness result claimed. |
| Continuation 1 | **ng2000.3 (2000)** | Old exact-probability question; a Boolean marginal construction can settle every fixed confidence below one. | Verified reduction from three-coloring with actual rooted-tree distributions; full rational-confidence dichotomy, jointly compatible small queries, three probabilities and witnesses supported on at most four trees. |
| Continuation 2 | **gei2017.1 (2018)** | A direct finite tree argument can settle the unweighted addition case and transfer approximation hardness. | Verified tournament-input arc-addition reduction and approximation-transfer bounds. Deletion and unrestricted editing remain open here. |
| Pivot | **docker2026.3 (2026)** | A recent question whose exact reversal condition admits a short structural reduction and a stronger all-budget characterization. | Verified exact-q reduction on subdivisions of cubic graphs, with a stronger scaling theorem for every at-most reversal budget. |

Three agents investigated different problems concurrently. The indel thread
pivoted when its natural reduction failed to preserve the stated model. The
completed work has one primary directory per problem; the two parsimony
catalogue entries share one directory because they ask the same degree-bound
question.

## Completed packages

### Degree-four parsimony refinement

Directory: [dcm2.2-bounded-degree-parsimony](../../drafts/dcm2.2-bounded-degree-parsimony/).

The input has `4n+2` distinct taxa, `7n+2` unrooted vertices, and exactly `n`
degree-four vertices along one path. The topology depends only on the number
of variables. Lean proves that every legal binary refinement is represented,
that its Fitch score equals the minimum over actual ancestral assignments,
and that its total score is the explicit baseline plus its unsatisfied-clause
count. Completing neutral choices preserves every excess budget.

The character count and alphabet alone do not explain the hardness: the
alphabet is binary, every character is balanced, and the general distance
formula gives a common Hamming ball of radius four for MAX-2-SAT. Baseline
attainment instead uses 3-SAT and radius six. No multiplicative approximation
ratio is inferred from the additive offset.

The continuation proves a complementary exact algorithm for arbitrary binary
characters on this same tree family. If each character is within Hamming
distance three of the common mixed-cherry background, its score depends on at
most one local choice. The total objective separates into independent
three-choice cost buckets, yielding an O(n(m+1)) optimizer. Radius four is
already NP-complete. The stronger sufficient condition is at most one variable
with two homogeneous pendant cherries per character; endpoint states and all
other character patterns are arbitrary. This boundary is specific to the
constructed tree family and its stated background.

The package includes a runnable JSON solver with optimal ancestral witnesses.
Validation: complete Lake build, all 888 declarations audited for standard
axioms, nine independent Challenge/Solution statements compiled, exact copied
definitions and metadata schema checked. Independent checks cover the original
91 cases, 22,102 arbitrary character/refinement pairs with 400 profile optima,
and a separate solver comparison on 1,498 characters, 21,526 scores and 120
profiles. The expanded eight-page PDF was rendered and inspected.

Sources include the [DCM2 paper](https://cdn.aaai.org/ISMB/1999/ISMB99-015.pdf),
[Wu–Moulton–Steel](https://pubmed.ncbi.nlm.nih.gov/19179705/), and
[Garey–Johnson–Stockmeyer](https://doi.org/10.1016/0304-3975(76)90059-1).
The manuscript records the conflicting solved marker in
[Steel's July 2018 list](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/conjectures_updated.pdf).
The mathematical reduction is verified; publication priority still needs
human literature review.

### Sparse reference occurrences in bi-rooted quartets

Directory: [ng2000.2-sparse-birooted-quartets](../../drafts/ng2000.2-sparse-birooted-quartets/).

The padding adds `p` fresh cherries with constraints `xa | b_i c_i`.
Compatibility is preserved in both directions for actual binary trees.
The number of occurrences of the other reference `y` stays unchanged, while
the output has `n+2p` active taxa and `m+p` quartet records. Taking `p=r^d`
gives `r^d <= n'` with polynomial size for each fixed `d`.

This is an elementary consequence of the published hardness theorem.
The same [2000 source paper](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/two-root.pdf)
already provides the `5^k` enumeration underlying the logarithmic-frequency
polynomial regime. The new package supplies exact formal tree semantics and
promises, not a full frequency dichotomy. It preserves connectedness of the
ordinary-label incidence graph when present; it does not claim a separate
connected-input hardness theorem without a corresponding source restriction.

Validation: complete Lake build, all 294 library/Solution declarations audited,
independent definitions checked, and exhaustive adjacency-tree/path checks
covering all source-quartet truth profiles on the tested leaf sets. The
five-page PDF was rendered and inspected.

### Robust st-orientations under exact reversal budgets

Directory: [docker2026.3-robust-orientations](../../drafts/docker2026.3-robust-orientations/).

Replace each edge by a path of length `q`. Every st-orientation of the
subdivision is forced to orient each path coherently, because each new vertex
has degree two and is neither the designated source nor the designated sink.
Lean proves that an orientation safe under exactly `q` reversals exists in
the subdivision if and only if a one-reversal-safe st-orientation exists in
the original graph. The established cubic-graph hardness theorem in
[Döcker–Linz](https://arxiv.org/abs/2608.28654) therefore gives NP-completeness
for each fixed `q >= 2`, even on subdivisions of cubic graphs.

The stronger theorem says that a coherent lift with path length `ell` is
safe under at most `K` reversals exactly when the original orientation is
safe under at most `floor(K/ell)`. The literal exactly-q case is proved
separately; exact and bounded reversal safety differ in general.

The formalization includes rational ranks equivalent to finite-graph
acyclicity, arbitrary target-orientation coherence, designated source/sink
preservation, simplicity, and exact vertex and edge counts. The degree-three
consequence follows directly from the verified incidence descriptions; no
separate numeric degree predicate or theory of NP is claimed as formalized.

Validation: all proof modules and eight independent Challenge/Solution
statements compiled, all 142 library/Solution declarations passed the axiom
audit, copied definitions and metadata checked, and 1,892 independent
reversal-budget comparisons plus 108 bipolar orientations checked. The
manuscript PDF was rendered and inspected.

## Further completed reductions

### Exact high-confidence expected subtrees

Directory: [ng2000.3-expected-subtrees](../../drafts/ng2000.3-expected-subtrees/).

For every fixed rational confidence `0 < c < 1`, exact subtree-probability
lifting is NP-complete. At `c = 1`, the known rooted-tree compatibility
algorithm applies. The construction uses only three- or six-leaf queries,
three probability values, jointly compatible input subtrees and active taxa
throughout. Every positive instance admits an explicit distribution on at most
four complete binary trees sharing one fixed backbone. For an arbitrary real
confidence below one, the construction also gives hardness on promised
rational-probability inputs by choosing a fixed rational alpha above it.

The reduction starts from graph three-coloring. A gate of mass alpha forces
all variable events on its support. Outside the gate, equal singleton masses
and zero pair intersections force one color at each vertex and different
colors across every edge. Three cyclic permutations of a proper coloring,
plus the all-true gate outcome, give the reverse witness. Disjoint three-leaf
tree gadgets realize variable events, while six-leaf queries realize their
conjunctions. Probability-one separation queries make this equivalence hold
for every candidate tree, not only for the constructed witnesses.

Lean verifies the actual finite input record list, arbitrary finite tree
laws, the literal delete-leaves-and-suppress-unary-vertices display semantics,
distinct complete taxa, the four-tree law, confidence and query-size promises,
and a quadratic record bound. Standard source three-coloring hardness,
rational-certificate bit bounds, and the known c=1 algorithm are explicitly
external. The primary question is [Ng–Steel–Wormald, pp. 233–234](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/two-root.pdf).

Independent checks use literal pruning rather than the formal triple
predicates: all 10,395 seven-leaf binary trees, 18 exact-rational four-tree
laws and 15,138 marginal equations passed, including simultaneous
compatibility and activity of every taxon.

Validation: all ten proof modules and twelve independent Challenge/Solution
statements compiled with automatic implicit parameters disabled. All 486
library/Solution declarations passed the standard-axiom audit; 58 copied
definitions and the statement headers match exactly. Metadata and comparator
configuration checks passed. The six-page PDF was independently reviewed
against Lean and every rendered page was inspected.

### Directed Fitch arc addition on tournament inputs

Directory: [gei2017.1-directed-fitch-completion](../../drafts/gei2017.1-directed-fitch-completion/).

Unweighted directed Fitch arc addition is NP-complete already when the input
is a tournament. This resolves the addition part of the original modification
question; deletion and unrestricted editing remain unclaimed.

For a tournament with n vertices and feedback vertex number p, append a
transitive tournament of M anchors, with all original-to-anchor arcs. Every
Fitch completion yields an acyclic source subset from the originals missing
an outgoing arc from a selected anchor. The last marked ancestors of these
vertices lie on the anchor's root path, and their depths give the required
rank. Conversely, a source acyclic subset gives an explicit marked caterpillar
completion. The finite bounds are

    M*p <= optimum added arcs <= M*p + n^2.

Taking `M = n^2 + 1` gives the exact decision reduction. Increasing M also
transfers approximation ratios with arbitrarily small fixed loss, so standard
tournament-feedback-vertex-set hardness gives APX-hardness and the
Unique-Games barrier below two. This is not asserted to be an L-reduction.
The integer-scaled approximation inequality is proved in Lean.

The formal model uses finite prefix-free leaf paths and marked edge prefixes,
so the reverse proof quantifies actual edge-labelled trees. It includes exact
cost blocks and complete nonduplicating vertex enumeration. Validation:
25 Lake jobs, 191 audited declarations, eight independent Palomar claims,
copied definitions and metadata schema checks passed. The independent audit
enumerates 27,893 literal marked trees, 3,266 resulting graphs, 7,035 anchor
checks and 90 amplified instances including every eligible small completion.
The normal comparator stopped at the host's NETLINK_ROUTE permission error.

The [2023 weighted completion result](https://arxiv.org/abs/2306.06878) is a
different optimization problem. The source NP/APX/Unique-Games hardness is
recorded in [Mnich–Vassilevska Williams–Végh](https://theory.stanford.edu/~virgi/fvsapprox.pdf).

## Parked: metric alignment hardness

The continuation also screened **wang1994.1**, **bonizzoni2001.4** and
**just2001.2** before pivoting to directed Fitch completion. The precise
zero-cost wildcard entries used in the old star-tree reduction violate the
triangle inequality. Replacing them by fixed positive costs introduces a
quadratic background while the bounded-degree MAXCUT source objective is
linear, so that direct repair does not preserve the required approximation
gap. The replicated templates and threshold-dependent test string in the
fixed-metric alignment proof also did not yield an immediate approximation
reduction. These are obstructions to the attempted routes, not impossibility
theorems. Detailed sources and remaining tasks are in the Fitch package's
research checkpoint. No catalogue resolution is claimed for those questions.

## Parked: binary unit-cost indel parsimony

The [2006 paper](https://doi.org/10.1142/S0219720006002168) establishes
unbounded-degree hardness. The later primary paper by Moutet, Rivals and
Pardi, [Algorithms to reconstruct past indels: The deletion-only parsimony
problem](https://doi.org/10.1371/journal.pcbi.1012585) (2025), still reports
the binary-tree complexity as unknown.

Replacing a hard star instance by a binary resolution introduces internal
branches on which one event can affect several leaves. The star objective
therefore ceases to decompose in the required way. Large branch-dependent
penalties could forbid these events, but would change the unit-cost model.
No state-forcing invariant repairing that reduction was established. A next
attempt needs such an invariant, a different binary-tree gadget, or an
algorithm exploiting the unit-cost structure. The catalogue status remains
open; this obstruction is a research note, not a formal impossibility theorem.

## Verification and submission boundary

Each completed directory includes a paper source/PDF, Lean project, independent
Challenge and Solution, comparator configuration, formalization metadata, and
reproduction scripts following the reference project layout.

The Lean packages prove the new finite reductions and their stated promises.
Classical source NP-completeness and the conventional encoding/certificate
runtime arguments are explicitly external to Lean. No source hardness is
smuggled into a new axiom.

The normal Palomar comparator was blocked before comparison for the parsimony,
quartet, expected-subtrees and Fitch projects by `bwrap: loopback: Failed to
create NETLINK_ROUTE socket: Operation not permitted`. The orientation project's clean-copy attempt stopped
earlier, while fetching the pinned Mathlib dependency, because `github.com`
could not be resolved in that execution context. No sandbox relaxation was
used. The manuscripts and package READMEs record that comparator/NanoDa
acceptance must be rerun on a compatible host. No Palomar submission or
independent human endorsement has been made.
