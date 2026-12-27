# Selection record — 29 November 2026

Historical selection record from the original draft. Current execution evidence for this package is in [verification.md](verification.md).
## Scope and duplication audit

The task targets theoretical entries in the catalogue's **Statistical consistency and model misspecification** family. At base commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`, the family contains 96 entries, including 75 theoretical questions. The continuation audit inspected all 213 pull requests returned by the repository search (open and closed, through PR #213), the question and draft catalogues, existing question directories, and retrieved prior-attempt records. Exact question identifiers were compared with titles and bodies. Citation-only name matches were not treated as previous attempts.

This is a bounded duplication and literature audit, not a guarantee of priority or novelty. The manuscript and `literature.md` state the mathematical scope and source-access limits.

A final direct GitHub pull-request search for each selected identifier
(`hendy2003.4`, `susko2011.3`, and `dinh2016.1`) returned no matches before
this batch's PRs were created.

Previously attempted questions were excluded, including `susko2004.1` ([#11](https://github.com/vltanh/phylogenetics-open-questions/pull/11)), `fischer2010.1`, `fischer2010.2`, `janson2004.2`, and `lambert2013.1` ([#32](https://github.com/vltanh/phylogenetics-open-questions/pull/32)), and `yang1994-statistical.3` ([#65](https://github.com/vltanh/phylogenetics-open-questions/pull/65)). The preceding batch's `cavender1981.4`, `britton2007.2`, and `scotland2015.2` were also excluded ([#177](https://github.com/vltanh/phylogenetics-open-questions/pull/177), [#178](https://github.com/vltanh/phylogenetics-open-questions/pull/178), [#185](https://github.com/vltanh/phylogenetics-open-questions/pull/185)).

## Parallel priorities

| Priority | Question | Original date | Reason |
| --- | --- | --- | --- |
| 1 | `hendy2003.4` | 2003 | An algorithmic multistate likelihood bound extending the authors' cherry reduction to a broad model class. |
| 2 | `susko2011.3` | 2011 | A finite-sample likelihood argument for consistency when a quartet's internal edge shrinks more slowly than the root-sample-size scale. |
| 3 | `dinh2016.1` | 2018 publication | Remove the known upper branch-length cap through uniform likelihood control and coercive regularization. |

The directory name `dinh2016.1` follows the catalogue identifier; its publication year is 2018. Each question has one directory and one draft PR. No catalogue entry is marked solved by this batch. The reference layout is `fischer2025-perfect.3-fixing-taxon-extremum`.

## Parked route: `chor2000-likelihood.2`

This older question was investigated first. The original paper uses the observed spectral values as counts of complementary site-pattern pairs. A continuum of optima at a completely randomizing edge would rely on the infinite-edge boundary. The analytic conjecture is directed at finite edges. Inspection of the [primary paper](https://www.cs.tau.ac.il/research/benny.chor/MBE.pdf) therefore ruled out presenting that boundary construction as a solution. The route was parked, and the agent moved to `hendy2003.4`. No finite-edge resolution was established and no PR is claimed for it.

## Verification terminology

The paper and Lean source are reviewed together, with independent finite checks. No Lean compilation, elaboration, kernel checking, Comparator, or NanoDa run is claimed. Challenge-file placeholders are intentional submission targets; implementation and solution files must contain no proof holes. The Palomar package is structurally prepared for submission; it has not been submitted or accepted.

## This question

**Result status: Claimed.** The original paper already imposes the molecular
clock for its tighter bounds. Its four-state extension request is answered
for all taxon counts by this package. Removing the clock and building a full
branch-and-bound search are separate directions, not gaps in `hendy2003.4`.

The selected target is the authors' requested extension of binary-model likelihood upper bounds to Jukes–Cantor and Kimura four-state models. The result treats a cherry with equal arm increment laws over an elementary abelian 2-group, without limiting the number of other taxa. It derives the factorization from a finite generative model, adds exact orbit corrections, and optimizes a two-leaf marginal order relaxation by pooling. Sharpness is stated for the relaxation; it is not a claim that every relaxation maximizer is attained by a phylogenetic tree. Arbitrary unequal-arm cherries and every possible non-group-based substitution model are outside the claimed theorem.
