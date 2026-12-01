# Research record

## Question and source audit

`bryant2001.1` asks whether Bryant–Steel Theorem 3.1 extends the
`O(n^(d+2))` bound from degrees 3 and 4 to every larger fixed degree. The source
is *Constructing Optimal Trees from Quartets*, Journal of Algorithms 38 (2001),
237–259, DOI [10.1006/jagm.2000.1133](https://doi.org/10.1006/jagm.2000.1133).
The [author manuscript](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/j_alg2.pdf)
was retrieved and read, particularly §§1.2, 2.2–2.4 and 3.1. The question occurs
immediately after Theorem 3.1. Section/theorem identifiers avoid the different
page numbering of the manuscript and journal versions.

The source explicitly permits negative weights. Its degree `d` is unrooted
maximum degree, giving at most `d-1` children after an outgroup is chosen.
Its general optimization bound is `O(n^4 k + n^2 d k^(d-1))`. It already counts,
represents and enumerates all optimum trees; those features are not new here.

The repository main tree, prior PR summaries and branch search did not identify
an earlier attempt for this question. Searches on 29–30 November 2026 for the exact question,
`split constrained quartet optimization`, weak compatibility with degree and
decomposition terms, and the original title with `Natarajan` found no later
resolution of this particular exponent. This is a limited source audit, not a
guarantee of historical priority.

The multiclass counting background is Haussler and Long, *A generalization of
Sauer's lemma*, Journal of Combinatorial Theory A 71 (1995), 219–240,
DOI [10.1016/0097-3165(95)90001-2](https://doi.org/10.1016/0097-3165(95)90001-2).
Its publication and subject were verified from the publisher's indexed record.
The author technical-report PDF returned gateway errors during the research source review;
we do not claim to have read it in full. The exact coarse bound used here is
proved self-contained in the paper and `Sauer.lean`, so no inaccessible source
statement is being assumed as a formal axiom.

## First result: retained specialized method

The original generating-pair argument gives four coordinates for the parent
and two children. Reserving two residual children led to a new linear list
bound: inside any residual set `R`, at most `2|R|` pairs of complementary input
clusters are possible. If two such splits cross, a finite Boolean-cube
argument permits no third distinct split; otherwise oriented sides are laminar
with at most two of each size.

Precomputing all disjoint cluster pairs indexed by their union is essential:
scanning the input again for each signature would lose the exponent. This
method gives `2|U|^5 binom(k,r-4)` candidates, degree-five `O(n^7)`, and the
larger-degree bound `O_d(n^(2d-3))`. It was the first published draft in this
question's directory. Its complete proofs, independent implementation and
checks remain as appendices and a potentially useful sparse-family bound.

## Strengthening to every fixed degree

The follow-up exploration first sought a quadratic bound on three-part residual
partitions. Encoding those partitions by three colors suggested multiclass
shattering. The decisive change was to encode the **whole decomposition**, not
only the residual children, and add an outside-parent color.

1. A valid `(r+1)`-coloring has every positive color fiber in the input cluster
   family, and also has the complement of its zero fiber in that family.
2. A Natarajan-shattered coordinate supplies two distinct available labels,
   represented as an edge between those labels.
3. A positive label incident to three coordinates can realize three fibers with
   patterns `110`, `101`, `011`, contradicting weak hierarchy. For the zero
   label choose the complementary patterns; the three **parent** clusters give
   the same contradiction. The parent condition is indispensable here.
4. Every label therefore has degree at most two. Double-counting incidences
   gives `2|I| <= 2(r+1)` and hence Natarajan dimension at most `r+1`.
5. A self-contained coarse multiclass Sauer proof gives at most
   `((r+1)^2+1)^(r+1) (|U|+1)^(r+1)` valid colorings. Every unordered literal
   decomposition has a labeling, and decoding recovers it. Thus the complete
   table has `O_r(n^(r+1))` entries.
6. Prefix traces, including the empty trace, preserve weak hierarchy. Extending
   a coloring and testing its fibers enumerates exactly all valid next-prefix
   states; it requires no difficult global extension oracle.
7. A single binary trie of `C ∪ {∅}` gives constant work per fiber transition.
   Store a trie pointer for the parent and for each child color. At the full
   taxon set reject empty child fibers and an artificial empty parent. This
   builds the table in `O_d(n^(d+1))` time.
8. The original `O(n^4 k + n^2 ||D||)` quartet recurrence yields
   **`O_d(n^(d+2))` for every fixed `d >= 4` on rooted weak hierarchies**.
   The published degree-three case completes the original weakly-compatible
   conjecture for every fixed `d >= 3`.

The coordinating agent independently checked the dimension argument, parent
complement case, trace closure, trie invariant, labeling/decoding bridge, and
runtime transfer. It supplied the generic Sauer source draft, which the
research agent independently read. No new mathematical assumption replaces
any of these steps.

Recognition also improves: compute pair closures and test the three-point
closure criterion, rather than scanning all cluster triples. The explicit
iff is proved in `weak_iff_pair_closure`. After the established size rejection,
recognition costs `O(n^5)` and does not spoil the degree-four bound.

## Formal correspondence

The main finite targets are the coarse Sauer bound, per-label incidence bound,
Natarajan dimension, valid-coloring and literal-table counts, trace closure,
prefix exactness, and exact equality of the decoded table with the original
partition definition. The labeling bridge constructs an actual coloring of
every literal partition; the reverse bridge proves disjointness and union.
All old residual targets remain, with paper references updated to appendices.

The tree/table correspondence and quartet optimization recurrence are explicitly
credited Bryant–Steel background. RAM accounting, bit complexity, the standard
interval example, and program extraction are outside the Lean targets. These
boundaries are stated in the paper. The entire proof library and Solution are
complete source drafts without custom axioms or admitted proofs; only the
independent Challenge contains intentional holes.

Integration on 30 November 2026 verified the pinned full Lean build, all 217
library/Solution declarations in an enforcing module-aware audit, and all 24
original Comparator targets with both NanoDa and Lean default kernels. All 69
public and private theorem statements and the definition module match the
immutable PR archive. Proof repairs preserve the manuscript routes. No external
Palomar submission or human specialist endorsement is claimed.

## Current scope and remaining work

The mathematical draft now resolves the original all-fixed-degree question;
it is no longer just the degree-five partial result. This remains a draft
claim with pinned Lean and kernel verification; historical priority and expert review remain open. The broader rooted result is
stated for `d >= 4`; no new `O(n^5)` degree-three algorithm is claimed for that
broader class.

The interval-family example has `binom(m+1,r+1)` decompositions, showing the
natural exponent for explicitly listing every tuple. Improving the quartet
recurrence's per-tuple cost or developing practical large-instance variants
remains separate work. The fixed-degree hypothesis is retained; the original
unbounded-degree hardness results are not contradicted.
