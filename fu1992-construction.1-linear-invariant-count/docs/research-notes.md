# Research record: fu1992-construction.1

Date: 2026-11-29. Catalogue base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Selection and prior-work screen

The task required a new, previously unattempted algebraic question. The parent research pass searched 213 pull requests, 228 remote heads, and the available local history (161 refs and 4,032 unique ledger text blobs). It found no mention or attempted directory for `fu1992-construction.1`. The earlier branch inventory also found no attempt. This screen establishes repository nonduplication, not mathematical novelty.

The Fu–Li question is old and directly asks for a count without constructing invariants. A complete basis was already known from Nguyen–Speed, making a count and shape extremum plausible. The promising route was therefore to compress the basis characterization into a finite-state count, with a self-contained source-model proof.

## Primary source access and exact model

Fu and Li, *Construction of linear invariants in phylogenetic inference*, Mathematical Biosciences 109(2):201–228 (1992), DOI `10.1016/0025-5564(92)90045-X`:

- The PubMed abstract was inspected: <https://pubmed.ncbi.nlm.nih.gov/1600286/>.
- It explicitly reports 16 independent invariants for an unrooted quartet.
- The catalogue quotes a recurrence from page 223 and asks about other branching shapes.
- Publisher PDF/landing access and targeted alternative-source searches did not produce the full text. OpenAlex reported no open-access location. The exact convention behind the catalogue recurrence is consequently unverified.

Nguyen and Speed, *A derivation of all linear invariants for a nonbalanced transversion model*, Journal of Molecular Evolution 35:60–76 (1992), DOI `10.1007/BF00160261`:

- Full primary source inspected: May 1991 Berkeley Technical Report 301, <https://digicoll.lib.berkeley.edu/record/85535/files/301.pdf>.
- Section 2 supplies the proportionally balanced transition family and semigroup constraints. The balanced specialization has equal transversion pairs and the two additional constraints `a+b=c+d`, `e+f=g+h`.
- Section 3 characterizes the complete rooted invariant basis. Section 4 supplies counts 54/68 for rooted quartets, 224/280/308 for five-leaf shapes, and distinguishes weak/strict unrooted constructions.
- The model page was visually checked, and the source constraints were independently reviewed by two agents. Full source text is linked rather than redistributed in the package.

The counted model has arbitrary root distribution and independently varying strictly positive source matrices. It does not impose stationarity, reversibility beyond the displayed source restrictions, a molecular clock, or a continuous-time embedding constraint.

## Established result and bridges

1. The observable basis `E,V,R,Y` conjugates exactly the literal source matrix family to `E -> E`, arbitrary `V -> span(E,V,R,Y)`, `R -> scalar R`, `Y -> scalar Y`.
2. Seven explicitly positive stochastic matrices span the seven elementary operators. Multilinearity proves equality of all homogeneous model relations and elementary-network relations.
3. A fixed positive invertible root stem `(I+U)/2` proves that the temporary extra stem does not change the ordinary rooted invariant space.
4. Pendant elementary maps isolate individual words. Exactly five attainable boundary support types occur, and their transitions are computed from the explicit pointwise multiplication table. This proves completeness for arbitrary linear combinations, not just individual vanishing words.
5. Explicit inverse tensor kernels and direct nucleotide probability pruning identify the counted coordinate space with the full ordinary pattern-coefficient invariant space.
6. The nonzero singleton state counts are `1,n,n`; hence `S((L,R))=S(L)S(R)-2|L||R|` and `dim=4^n-S`. The count uses exactly `n-1` merges.
7. The factorization `U(a+b)-U(a)U(b)+2ab=(14/81)(4^a-3a-1)(4^b-3b-1)` proves the sharp minimum `(2*4^n-6n-2)/9`, with equality exactly for rooted caterpillars.

## Novelty limits and routes deliberately stopped

Nguyen–Speed's complete invariant basis is prior work. The present contribution is the scalar arbitrary-rooted-shape count, exact finite representation proof tied to the literal stochastic interior, and sharp caterpillar extremum. Focused searches for balanced-transversion counts, recurrence, caterpillars, and Nguyen–Speed counting did not locate these counting results. This is not an exhaustive novelty certification.

The rooted caterpillar recurrence here gives 906 at six leaves. Applying the catalogue's quoted recurrence literally to the known rooted five-leaf count would give a different number. Without the original page 223, this is a scope ambiguity, not evidence of a source error. The package does not assert a correction of Fu–Li's recurrence.

The unknown-root weak space is an intersection over root positions. Its dimension is not determined by the dimensions of the individual rooted spaces. A tentative direct unrooted criterion was considered but not established, and no unrooted count beyond the cited source example is claimed.

A potential extension to fixed positive proportional-balance parameters has a similar multiplication pattern, but the complete literal positive-operator bridge was not formalized for that family. That extension is not part of the paper's results.

A closed shape description of the maximum invariant dimension was not pursued after the sharp minimum was established. A naive equal-size split conjecture is not justified. The algorithm already computes every specified rooted shape; no maximizer theorem is claimed.

## Verification and independent review

The parent and another research agent reviewed the literal constraints, root-stem argument, network multilinearity, coordinate completeness, raw pattern bridge, scalar recurrence, and sharp equality. They found no substantive mathematical or paper–Lean mismatch. A missing finite-sum distributivity rewrite in a draft proof was corrected during source review.

`checks/verify.py` uses exact arithmetic for the source family, positive frame, support transitions, tensor conversion, and extremal factorization. The separate source-inspired LCA witness test agrees with the automaton over all 208,468 word/shape instances through seven leaves. Direct raw nucleotide/observable comparisons cover 596 columns. The parent independently reran these checks successfully.

No Lean compilation, kernel verification, transitive axiom audit, Comparator, or NanoDa invocation was performed. The proof library has complete source proofs and no added axioms or holes; the independent Challenge has 22 intentional placeholders. Every numbered paper result is mapped in `claim-map.tsv`. The package is prepared for review and submission, not submitted.
