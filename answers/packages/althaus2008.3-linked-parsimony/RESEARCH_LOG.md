# Selection and research record

## Why this question

`althaus2008.3` is an 18-year-old theoretical network-inference question with
a concrete algorithmic target: replace unit mutations by arbitrary costs.
The same linked-site formulation also exposes the extension to multiple
reticulations (`althaus2008.1`). The original problem is global reconstruction,
so a fixed-graph Sankoff observation alone would be insufficient.

The earlier network round in PR #51 parked this route because a fixed-graph
weighted recurrence did not justify the source's global Hamming-specific
pruning rules. This package avoids those unproved rules and gives a literal
complete finite topology generator, exact evaluator and safe independent-site
pruning. The search is exponential and has no claim of superior empirical
scalability.

## Source and priority audit

The conference source is
<https://doi.org/10.1007/978-3-540-68552-4_21>.
Its full model and algorithm were read in the author's dissertation,
<https://d-nb.info/1051324181/34>, Section 1.9, pp. 72-81.
The primary objective charges every ordinary incoming edge and one selected
incoming reticulation edge per site, plus a penalty when a reticulation changes
parental origin between consecutive sites. Suppressed displayed trees alone
do not faithfully specify arbitrary nonmetric direct costs.

Kannan and Wheeler (2014),
<https://doi.org/10.1089/cmb.2013.0134>, already give exact dynamic programming
for general-cost hardwired/softwired parsimony. The present evaluator retains
the additional linkage term across sites. Sankoff tree dynamic programming
and Viterbi optimization are credited established ingredients.

Felzenszwalb and Huttenlocher (2012),
<https://doi.org/10.4086/toc.2012.v008a019>, provide classical separable
minimum-transform background. The `r*2^r` transform is not presented as a new
general-purpose algorithm. Earlier recombination/parsimony methods and the
original one-recombination procedure also already use dynamic programming.
Targeted primary-source searches did not establish a prior identical
all-reticulation implementation of the source objective with the full
nonmetric topology convention. This is not a publication-priority certificate.

The independent HMM aggregation work in PR #30 concerns exact state quotients
and does not supply this coupled parsimony/scoring construction.

## Strengthening during development

1. Began with arbitrary directed matrices on a fixed one-reticulation graph.
2. Extended the switching state to every reticulation and used a materialized
   separable min-plus transform, with actual predecessor witnesses.
3. Added literal complete topology enumeration and end-to-end reconstruction.
4. Added a precise suppression criterion: universal path domination iff the
   directed triangle inequality holds.
5. Added finite cycle removal and shortest-path completion for arbitrary unary
   subdivision semantics. A literal expanded graph realizes the original
   direct costs, including zero-cost prefixes on unselected incoming
   reticulation arcs.
6. Added recursive tree-message optimality and witnesses to Lean, rather than
   merely assuming site scores were correct.

The formalization follows the paper's finite arguments. It does not claim
that the complete Python reconstruction program was extracted or verified.
The graph-level bridges are listed in the README and manuscript.

Final source review checked all independent target conclusions and section
parameters. The target generator recognizes only proof assignments outside
binders, comments, and strings; a named-argument regression prevents silent
statement truncation. Unused finite-type instances are omitted from the
trace-bound and pruning targets, matching Lean's section-variable behavior.
The shortest-path consequence explicitly assumes a common nonnegative,
zero-diagonal matrix; the direct reduced-topology evaluator does not need
that extra restriction.

## What remains open here

- Efficient weighted analogues of the source's Hamming-specific global
  pruning rules and performance at biological dataset sizes.
- Stronger parameterized global-search bounds that avoid enumeration of all
  reduced topologies.
- Full formalization of topological graph serialization, generator
  completeness, graph-wide subdivision lifting and implementation extraction.
- Lean elaboration, kernel/axiom checks, Comparator and independent human
  mathematical review.

Both catalogue questions should remain **partial** for this package. The
claimed algorithmic and semantic scope is explicit, and no fixed-network
theorem is described as a solved unrestricted inference problem.

## Independent review before PR

The root agent and an independent sibling agent reviewed the paper, the original
Section 1.9 source objective, every Lean proof module, and the reference code.
The exact checks were independently rerun. Review made the zero-diagonal
restriction for subdivision completion explicit, stated positive alphabet and
alignment sizes, and separated the materialized transform's operation count
from the recursive Lean specification.

The final source check compares all 16 complete Challenge/Solution target
headers, checks copied definitions and proof sources, checks the pinned project
identity/dependencies, and validates metadata against the official v0.4 schema.
Named-argument binders are handled by a top-level proof-delimiter scan. No
Lean compiler, kernel audit, Comparator, or NanoDa was invoked.
