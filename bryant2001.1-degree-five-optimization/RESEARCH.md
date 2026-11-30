# Research record

## Selection and original scope

The catalogue's `bryant2001.1` asks whether Theorem 3.1 of Bryant and Steel's
2001 paper extends from degree 3 or 4 to larger fixed degrees. The source is
*Constructing Optimal Trees from Quartets*, Journal of Algorithms 38, 237–259,
DOI [10.1006/jagm.2000.1133](https://doi.org/10.1006/jagm.2000.1133).

The complete [author manuscript](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/j_alg2.pdf)
was retrieved and read, particularly §§1.2, 2.2–2.4 and 3.1. The journal version
and author manuscript have different page numbering, so section/theorem and
equation identifiers are used. The question occurs immediately after Theorem 3.1.

Source findings:

- The original problem permits **negative** quartet weights.
- `d` bounds the maximum unrooted vertex degree; its complete decomposition
  table has at most `d-1` child clusters in each tuple.
- The existing general bound is `O(n^4 k + n^2 d k^(d-1))`.
- For weakly compatible splits, the old proof gets `O(n^(d+2))` only at
  degrees 3 and 4 using three- and four-taxon signatures.
- The paper already counts, represents and enumerates all optimal trees in
  a decomposition table. That functionality is not claimed as new here.

The repository main tree, prior PR summaries and branch search did not identify
an existing attempt for this question. Searches for the exact question,
`split constrained quartet optimization`, `weakly compatible` with degree and
decomposition terms found the original paper and later background work, but no
later resolution of this particular bound. This is a limited source audit,
not a guarantee of bibliographic novelty. Expert review remains appropriate.

## Proof route

1. The original generating-pair argument gives a four-taxon signature for the
   parent and two children.
2. A first approach specified `r-3` further children by pairs and obtained
   `O(n^(2r-2))` candidates. It improves the generic exponent but misses degree
   five. This route was superseded, not packaged as a separate result.
3. The successful step retains two residual children. Both complementary
   residual halves must be input clusters. A crossing pair of residual splits
   permits no third distinct split: the three membership coordinates have only
   six admissible Boolean-cube patterns.
4. In the absence of crossings, orient residual splits away from one taxon.
   They are laminar, and three equally sized sides would be disjoint. Their
   complementary clusters would violate weak hierarchy. Thus every cardinality
   has at most two entries, giving a linear list bound.
5. Precomputing lists for **all** residual unions avoids a hidden `O(k)` or
   `O(k^2)` scan for every signature. This is essential to the running time.
6. The resulting count is `2|U|^5 binom(k,r-4)`, giving degree five `O(n^7)`
   and every fixed degree `O_d(n^(2d-3))`.
7. Every new finite lemma uses only rooted weak hierarchy. Generic quartet-score
   preprocessing `O(n^4 k)` is already dominated by the new bound; the original
   full weak-compatibility chain decomposition is unnecessary at degree five.

The coordinating agent independently checked the cube enumeration and the
signature-counting argument. A separate concrete tree scorer checks the actual
signed quartet objective, including negative optima and infeasible cases.

## Formal boundary and correspondence

Every new finite-set theorem has a complete Lean source proof and an exactly
matching independent Challenge/Solution statement. Pair generation is reproved
instead of assumed. The cube classification is a finite `decide` proof over all
256 corner subsets. Residual lists, signatures, candidate assembly, actual input
partitions and exact enumeration are explicitly defined.

The main running-time consequence invokes Bryant–Steel's existing tree/table
correspondence and optimization recurrence. These are credited background rather
than a new formal tree library. The new table-completeness/count inputs and the
scalar polynomial envelopes are formal targets. This distinction is explicit in
the paper, README and metadata. No assumption equivalent to the new result is
introduced. Program extraction and bit complexity are not formalized.

All Lean code is uncompiled. Static source review and exact finite Python checks
cannot replace Lean's kernel or establish theorem elaboration. The prepared
Comparator and axiom audit are future validation steps, not completed runs.

## What remains open

- The original conjectured `O(n^(d+2))` algorithm for **every** fixed `d >= 6`.
- The precise best residual-list constant; `2|R|` is intentionally sufficient
  rather than claimed sharp.
- Whether a different signature family or implicit optimization avoids the
  `binom(k,r-4)` factor.
- Practical scaling beyond the exact small-instance prototype.

No question is marked globally solved. The exact partial result is the new
degree-five case plus the uniform larger-degree improvement and broader input
class. No external submission has been made.
