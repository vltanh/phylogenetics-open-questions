# Independent mathematical and source audit

Date: 2026-11-29 (America/Chicago). Reviewer: a separate OpenAI Codex agent. This record is
source review, not human peer review or Lean kernel verification. No Lean
compiler, axiom replay, or Palomar Comparator was run.

## Mathematical checks

The proposed score is the ordinary six-taxon BME score plus the six BME
scores obtained by deleting one leaf and suppressing its resulting
degree-two vertex. Each summand is a linear function of the original
dissimilarity. The complete sum is invariant under relabelling.

The class-membership check targets the right conjecture. Kleinman's
[dissertation](https://escholarship.org/content/qt6cp9n3nj/qt6cp9n3nj.pdf),
Section 3.4, deliberately drops the exact-tree-length normalization used
earlier in Definition 3.1.1. The proposed split weights are 6 for trivial
splits and 7 for nontrivial splits. On its own tree metric, the score is
therefore six times total pendant length plus seven times total internal
length. This is allowed in the generalized class and does not contradict
the earlier normalized uniqueness theorem. The finite coefficient identity
checks the literal formula (3.9), including the zero value on the empty
split; membership is not inferred merely from calling the score BME-like.

The tree representation is complete. Canonical split masks omit taxon 5,
so compatibility is exactly intersection equal to zero or to one of the
two masks: the fourth intersection always contains taxon 5. Three distinct
compatible nontrivial splits, with the six trivial splits added, represent
an unrooted binary six-taxon tree by the standard split representation.
The explicit list is checked against the entire compatible-triple set,
and injectivity is checked. The independent Python construction by leaf
insertion also produces exactly these 105 labelled topologies.

Both score normalizations are consistent. An integer coefficient is 16
times its ordinary unordered-pair coefficient; the formal score sums both
orientations, so division by 32 gives the usual BME or mixture score.
Graph path and deletion checks independently confirm the coefficients.

## Continuous safety guarantee

The all-real-parameter argument is substantive. For every ordered pair of
distinct trees, the certificate checks nonnegative split gaps, positive
coefficient-difference norm, and twice the total split gap at least that
norm. For arbitrary real edge weights bounded below by a positive `m`,
the ideal score gap is at least `m` times the total split gap. Coordinate
errors bounded by `epsilon` reduce this gap by at most `epsilon` times
the coefficient-difference norm. Thus `epsilon < m/2` makes every
competitor strictly worse. This proves the safety guarantee on all real
inputs in the stated neighborhood, rather than only on enumerated metrics.

The upper bound is also present. The two distinct witness topologies with
all edge weights equal to one have distance arrays differing by at most
one in each coordinate. Their midpoint lies within one half of each.
The mixture scores of the two trees at this midpoint are equal, which
contradicts the strict minimum required by any larger formal radius. The
two-center construction also explains why an arbitrary deterministic tie
rule cannot evade the usual reconstruction upper bound.

The supplied dissimilarity has positive off-diagonal entries and strict
triangle inequalities. Its BME and mixture winners are distinct and
strictly unique. The positive score margins therefore do not depend on
how ties are handled.

The root agent independently reconstructed the 105 split systems and
reproduced the witness and full mixture cone certificate. This reviewer
also replayed all 10,920 ordered-pair cone certificates for the ordinary
BME coefficients, which are a separate assertion of the manuscript.

## Lean source inspection

Reviewed `Defs.lean`, `Data.lean`, `Certificates.lean`, `Robustness.lean`,
and `Main.lean`, together with the Python checker and recorded results.
The finite targets compare the tabulated coefficients with actual
split/deletion definitions, certify tree enumeration, check formula (3.9),
and establish the cone inequalities. The final theorem does not assume
the desired radius, class membership, or different minima.

Review identified a likely tactic failure in the generic cone proof:
the integer-certificate inequality needed explicit multiplication by the
positive real lower bound before arithmetic normalization. The author
added `mul_le_mul_of_nonneg_left hcertificate (le_of_lt hm)`; the updated
argument has been reinspected.

The finite propositions use ordinary `decide`; there are no new axioms,
unsafe declarations, or native evaluation escapes in the reviewed proof
library. Their truth was independently checked by exact Python arithmetic,
but the Lean decision procedures have not been executed. In particular,
elaboration and resource use of the larger finite checks remain untested.
The generic real inequalities are written as explicit mathematical proofs.

## Manuscript and submission alignment

The manuscript's main six-taxon theorem agrees with the formal definitions
and conclusions. In particular, the formal radius quantifies over every
positive real edge-length assignment and every real coordinate error;
the tree set is exhaustive; and the claimed score minima are global.
Auxiliary finite statements now establish attainment of both competitor
bounds, zero pendant-split gaps, the exact minimum triangle slack, and a
coordinate attaining the midpoint construction's unit metric difference.
These additions close the exact-value gaps identified during review.

The unrestricted weighted-observation separation theorem is formalized
directly. Its phylogenetic restriction-mixture corollary cites the known
general BME radius theorem and the usual tree restriction interpretation
as background. The manuscript explicitly distinguishes that application
from the self-contained six-taxon certificate and does not claim a full
arbitrary-taxon Lean development. Disagreement at every larger taxon count
remains a research checkpoint, not a theorem.

The final Palomar package has eight selected targets. The independent
Challenge imports only Mathlib and contains the entire genuine `Defs.lean`
file byte for byte; the Solution imports the proof library rather than
the Challenge. Every selected signature agrees between the Challenge,
Solution, and source theorem. Only the Challenge has intentional proof
placeholders. The source-only audit passed, and the Comparator target list
and permitted-axiom policy match the supplied audit script. The reference
project's Lean/Mathlib pin and dependency manifest are preserved.

README and registry metadata accurately describe the mathematical scope,
external background, deferred extension, and uncompiled status. The root
agent independently validated the registry metadata against the recorded
official v0.4 JSON schema with zero errors. This does not substitute for
running Lean or the Comparator; both remain explicitly outstanding. No
remaining mathematical or manuscript/source-alignment blocker was found
in this review.
