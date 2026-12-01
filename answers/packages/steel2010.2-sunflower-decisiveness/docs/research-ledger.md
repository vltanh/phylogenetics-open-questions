# Research ledger

## Selection and bounded search

The initial assigned candidate was `leclerc1995.5`, least-squares fitting of a tree metric while retaining a given minimum spanning tree and its edge values. The equal-star route leads to a clean reduction from continuous ultrametric fitting, but the repository's open PR **#41 already develops that route**. Its full body was checked in the session's open-PR inventory. No duplicate directory or claim was produced. This is a throughput decision, not a claim that the original problem has been fully settled.

The selected question is `steel2010.2`, in the catalogue's combinatorics/tree characterization hub. Its exact request is probability bounds for more than two taxon subsets. The main source explicitly mentions a Pólya-urn calculation for two sets before posing the many-set direction. This made unrestricted sunflower coverage a close extension of the original authors' intended approach. Existing repository directories and open-PR summaries involving Sanderson/Steel decisiveness were checked; they address other coverage constructions, not this sunflower/core-edge count.

## Primary sources

1. **Steel and Sanderson (2010), Characterizing phylogenetically decisive taxon coverage.** DOI: <https://doi.org/10.1016/j.aml.2009.08.009>. Author PDF: <https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/steel_sanderson.pdf>. arXiv: <https://arxiv.org/abs/0906.4875>. Theorem 3's proof gives the two-set attachment-edge criterion; Section 3.1, page 86, asks for the many-set probability bounds. The source also explains fixed-order leaf insertion and the Pólya-urn connection.
2. **Bryant, Böcker, Dress, and Steel (2000), Algorithmic aspects of tree amalgamation.** DOI: <https://doi.org/10.1006/jagm.2000.1116>. Repository record: <https://ir.canterbury.ac.nz/items/eecab983-15d2-471a-859c-3ca3b8f5874b>. Its two-tree uniqueness criterion is the background used by Steel and Sanderson's attachment interpretation.
3. **Steel and Penny (1993), Distributions of tree comparison metrics—Some new results.** DOI: <https://doi.org/10.1093/sysbio/42.2.126>. Cited by Steel and Sanderson for uniform tree generation. The elementary fixed-order insertion/deletion bijection is restated in this draft; the 1993 paper was not required for any new unproved assertion beyond that correspondence.

Searches combined the exact open-problem title, sunflower/common-core taxon coverage, random-tree decisiveness, and edge/urn occupancy. No exact matching published sunflower algorithm was located in the bounded search. This does not establish priority. The elementary occupancy recurrence belongs to the classical urn framework and is not separately claimed as new. Specialist literature review remains necessary before a novelty claim or journal submission.

No external paper PDFs are redistributed in this directory.

## Established result

- For sunflower coverage, uniqueness is equivalent to pairwise disjoint occupied core-edge supports. Both directions follow from the published two-set theorem; the converse preserves the whole complementary union.
- The explicit finite insertion histories have exact count `Σ_B (E)_B [z^B]∏A_m(z)`.
- Polynomial convolution gives `O(r+N·min(E,N))` arithmetic operations and `O(min(E,N)+1)` arithmetic workspace.
- Positivity holds exactly when the number of nonempty petals is at most `E=2|C|−3`.
- Any assignment of extra taxa to containing loci yields a sunflower lower bound for a more general common-core cover.

The exact theorem has no fixed-size cut-off. The general problem with arbitrary overlapping sets is still open here. The scope and formalization boundary are stated in the paper and theorem map.

## Deferred collision-moment extension

These calculations were derived and independently checked during exploration, but **are not claims of the submitted formal theorem package**. Completing their concrete event-count formalization is a separate task.

Let `K=Σ_{i<j}m_i m_j` be the number of cross-color leaf pairs. For the reinforcement-two urn with `E` initial unit bins, the candidate exact event probabilities are

\[
q_2=\frac3{E+2},\qquad
q_3=\frac{15}{(E+2)(E+4)},\qquad
q_{22}=\frac{9E+96}{(E+2)(E+4)(E+6)}.
\]

Here `q_3` concerns three specified leaves in one bin and `q_22` concerns two disjoint specified pairs each colliding, allowing both pairs to share a bin. The `96` includes the all-four-in-one-bin contribution; omitting it gives an incorrect four-leaf moment.

With `W=Σ_i m_i·binom(N−m_i,2)` and `D₂=binom(K,2)−W`, set `μ=Kq₂`, `ν=Wq₃+D₂q₂₂`. Inclusion-exclusion and a second-moment argument suggest the bounds

\[
\max(0,1-\mu)\le p\le
\min\left(1,1-\mu+\nu,1-\frac{\mu^2}{\mu+2\nu}\right),
\]

using the final expression only when `K>0`. The source-audit review correctly identified that rational simplification alone does not prove the event counts, and assuming the Cauchy conclusion does not formalize the second-moment step. Those provisional wrappers were removed. These formulas are preserved only to make a later continuation efficient; the calculator and submitted targets use the exact enumeration instead.

## Next work in the original direction

The strongest immediate next step is the exact probability for covers whose noncore taxa occur in several loci. A common core alone does not make the private sets disjoint; merely reusing the sunflower equality would be invalid. The current assignment reduction supplies a valid lower bound, but an optimized assignment rule, overlap-aware exact algorithm, and bounds without a common core remain to be developed. Stronger moment estimates can be added after concrete count identities and finite probability inequalities receive matching formal proofs.
