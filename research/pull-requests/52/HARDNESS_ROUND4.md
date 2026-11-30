# Hardness and approximation research: fourth batch

## Selection

This continuation starts from `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
Existing pull requests through #43 were inspected before choosing three
different questions. The current repository keeps `questions.tsv` and the
question directories at its root; the historical `random-notes/` prefix is
absent. Three research agents worked in parallel, with independent review
and literal-object checks by the coordinating agent.

A final publication check also inspected the concurrently opened PRs
#44--#51. [PR #51](https://github.com/vltanh/phylogenetics-open-questions/pull/51)
independently addresses `li2014.3` through pair-seed closure. That overlap
was discovered after this batch's proofs were complete and is recorded in
the cluster manuscript and source notes. Its general-family algorithm uses
`O(m n^3)` operations for minimum search, where `m` counts input hard clades:
for two trees, `O(n^4)` for search and `O(n^5)` for a complete sequence.
The component method here improves the two-tree bounds to `O(n^3)` and
`O(n^4)`, respectively, adds the explicit nonnegative weighted candidate
characterization, and provides a separate proof through minimal-step
diamonds. The shared longest-sequence conclusion is not presented as a
second independent priority claim. Both draft implementations remain
separately reviewable; this PR does not alter the concurrent branch.

The 1998 question received priority for age and a clear candidate restriction.
The 2012 question offers a concrete approximation question about a specified
heuristic. The 2014 question offers a practical exact algorithm in place of
an exponential dependence on multifurcation degree.

| Question | Result developed | Scope |
| --- | --- | --- |
| `ravi1998.2` | For every fixed subset limit `p>=2`, medians of original leaf subsets have worst-case star approximation supremum exactly two. The entire tied-median pool and both optima are characterized. | One-letter inputs and an explicit supplied metric table. The alphabet and table grow. No fixed-alphabet or computational-inapproximability result is claimed. |
| `tazehkand2012.4` | The static rooted-triplet FastTree heuristic has no constant approximation factor, even on compatible inputs and for every tie order. On reflective input it recovers every source triplet under the refined scores. | The bad family's retained fraction is `3(3n+1)/(n^2+6n+5)`, on `3n+1` taxa. A matching universal finite-size guarantee remains open. This is not the likelihood software of Price et al. |
| `li2014.3` | Safe overlap components characterize all shared sibling unions. A minimum union, including nonnegative weights, can be found in cubic time independently of degree. Minimal contractions have commuting diamonds and give longest cluster sequences. | Soft multifurcations, identical labelled leaf sets, and the literal sibling-union definition. This solves a preprocessing problem, not the hybridization-number problem itself. |

## Strengthening and decisions

The alignment construction was extended from three-leaf medians to every
fixed subset size, from selected median representatives to **all** ties,
and from point labels to arbitrary finite words with literal alignment-column
semantics. It gives a unique unrestricted optimum, an exact restricted
optimum, explicit witnesses against every factor `2-1/q`, and positive
scoring costs whose maximum/minimum ratio is at most `9/2`. The classical
leaf-medoid upper bound is credited and included to certify sharpness.

The FastTree construction was extended to compatible unweighted instances
and arbitrary tie breaking. Its analysis follows the actual source rule:
compute `+1/-1/-1` pair scores once, sort once, and merge distinct components.
The reflective result derives the score `N+2-2|LCA|` and proves preservation
through literal prefix connectivity. The source's earlier reflective
observation is credited. A general matching guarantee in terms of `N` was
not established; the package records that boundary instead of claiming
a complete asymptotic worst-case characterization.

The cluster result was extended from a fixed parent pair to the actual
trees, nonnegative weighted search, explicit algorithm witnesses, and
repeated contractions. The independent sequence audit checks all rooted
multifurcating tree pairs through five leaves and seeded pairs on six leaves.
The paper separates the component-search algorithm from the global
contraction proof and states its treatment of the final residual pair.

## Sources and prior work

- Ravi and Kececioglu (1998), Sections 2 and 4, provide the candidate rule
  and arbitrary-tree question. The full
  [author manuscript](https://www2.cs.arizona.edu/people/kece/Research/papers/RK98.ps)
  was inspected. Wang--Gusfield (1997), Wang--Jiang--Gusfield (2000), and
  Lancia--Ravi's GESTALT paper are credited for their prior algorithms.
- Tazehkand, Hashemi, and Poormohammadi, arXiv:1205.3532 and
  [Algorithms 6 (2013), 396--406](https://www.mdpi.com/1999-4893/6/3/396),
  Algorithm 1 and Section 5, define the precise FastTree variant and question.
- Li's thesis, title page dated August 2014, Sections 7.1 and 8, defines
  shared sibling unions and asks for efficient minimal cluster sequences.
  Its original search costs `O(n^3 4^d)`. The
  [primary thesis](https://dalspaceb.library.dal.ca/server/api/core/bitstreams/fe7f80da-348a-4971-8193-d08e4fba8475/content)
  was inspected. Li--Zeh's
  [ESA 2017 paper](https://doi.org/10.4230/LIPIcs.ESA.2017.56) supplies relevant
  cluster-partitioning background; it is not treated as a proof of the
  unrestricted sibling-union search claim made here.

Targeted published-literature checks did not establish an earlier identical
algorithmic result. The concurrent draft overlap is described above. This
is not an exhaustive priority certification. The source notes in each
directory record the model distinctions and attribution in more detail.

## Deliverables and review status

Each question has its own manuscript PDF/TeX, Lean project, independent
Challenge and Solution, v0.4 metadata, Comparator configuration, source
notes, computational checks, and reproducible source archive.
[PALOMAR_ROUND4.md](PALOMAR_ROUND4.md) lists the projects;
[VERIFICATION_ROUND4.md](VERIFICATION_ROUND4.md) records the checks.

The Lean files are **source-reviewed, uncompiled drafts**, as requested.
No elaboration, kernel replay, runtime axiom audit, Comparator, NanoDa,
human-review, author-endorsement, or Palomar-acceptance claim is made.
Intentional Challenge holes are separate from the supplied proofs.
