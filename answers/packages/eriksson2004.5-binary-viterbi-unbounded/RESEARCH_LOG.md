# Research and scope record

## Selection

Question `eriksson2004.5` records Conjecture 4 of Nicholas Eriksson's 2004 paper
[*Toric ideals of homogeneous phylogenetic models*](https://www.nickeriksson.com/pdf/phylogenetic-paper.pdf).
It asks whether binary Viterbi polytope vertex counts have a uniform bound as
the tree varies. This was selected because an explicit unbounded family would
settle the original conjecture, with a stronger consequence than another
finite computation or a generic optimization lemma.

The initial audit considered the same paper's quadratic-generation,
quadratic-Gröbner-basis, and vertex questions. The source was read directly,
including the observation that its transition-matrix rows are not normalized.
The original binary-tree convention is full outdegree two and is enforced by
the Lean `Tree` datatype and the computational tree generator.

## Avoidance of earlier repository work

The previously attempted `eriksson2004.3` path-cubic and `eriksson2004.4`
broom-degree questions were excluded. The branch inventory and available
research ledgers were inspected before selecting a new question. A final
fetch-and-audit by the coordinating agent examined 161 remote references for
the chosen question prefix and all-state GitHub PR search for
`eriksson2004.5`; no earlier matching directory or PR was found. This is the
scope of the repository duplicate check, not a claim that no mathematician has
ever worked on the question.

## Literature checked

- Eriksson, *Toric ideals of homogeneous phylogenetic models*, ISSAC 2004,
  [DOI](https://doi.org/10.1145/1005285.1005308),
  [author PDF](https://www.nickeriksson.com/pdf/phylogenetic-paper.pdf),
  [arXiv](https://arxiv.org/abs/math/0401175): original definitions, binary-tree
  convention, completely odd case, computations, and Conjecture 4.
- Kuo, *Viterbi sequences and polytopes*, Journal of Symbolic Computation 41(2)
  (2006), 151–163, [arXiv](https://arxiv.org/abs/math/0401342): boundedness in
  the path case, which does not settle the binary-tree conjecture.
- Searches combining the original title, author, Viterbi polytopes, binary
  trees, Conjecture 4, and vertex boundedness returned no later resolution of
  this conjecture in the results inspected. The coordinating agent refreshed
  that search independently.

The novelty claim is limited to the explicit construction and proof presented
here, subject to this literature audit. A universal assertion about all prior
literature is not made.

## Routes stopped

For the untouched quadratic-generation and Gröbner-basis questions, an initial
exact enumeration of small monomial configurations and Hilbert-function
prefixes did not produce the desired obstruction. The relevant inverse-series
diagnostic had no negative coefficient in the prefixes inspected. This proves
neither quadratic generation nor the existence of a quadratic Gröbner basis;
that route was stopped without packaging a claim. Duplicate monomials and
their linear relations would need to be handled explicitly before any future
Koszul-obstruction argument.

The vertex route first yielded a family of scalar hinges. The remaining work
was substantial: insulate the gadgets against parent interactions, account
for the actual root, translate to literal full-binary observed trees, and
prove that the profiles are exposed in the full four-coordinate polytope.
All four bridges are included in both the manuscript and the Lean draft.

## Established result and checks

For each `k ≥ 1`, the construction has `30k² + 42k − 1` vertices and at least
`k+1` distinct exposed profiles. Its exact support function and exponent
formulas appear in the README and paper. This disproves the original uniform
bound and yields square-root growth for the maximum over tree sizes at most
`n`. The source proof establishes this for all `k`, not only the test range.

An independent agent reviewed the recurrence, size formulas, root parity
correction, face-to-full-polytope penalty, and real convex-hull exposure
argument. Exact dynamic programming over all actual vertex labelings checked
192 rational parameters and 90 unique profiles for `1 ≤ k ≤ 12`, reaching
4,823 actual tree vertices. The saved checker is separately runnable. No Lean
compilation, axiom audit, Comparator, or NanoDa run was performed.

## What remains open

- The best possible growth rate of the largest vertex count as tree size grows.
- Comparable lower bounds at every admissible exact tree size.
- Which constructed profiles are attainable under row-normalized stochastic
  transition matrices, an additional restriction excluded in the original
  polytope formulation.
- The same source's general quadratic-generation and Gröbner-basis questions.
- Independent human review and Palomar registry submission of the draft.

Optional symmetries can add further vertices, but were not incorporated into
the claimed theorem. The packaged result focuses on the proved parametric
family and complete model-to-polytope argument.


## Integration verification — 30 November 2026

The pinned Lean/Mathlib project now builds. All twelve original targets pass independent Challenge comparison with both Lean and NanoDa kernels. The whole-library/Solution audit permits only standard axioms across 333 declarations. All 53 original theorem headers and the complete shared definition block are preserved. Exact all-labeling DP reruns pass the 192 parameter and 90 unique-profile checks. Repairs, formal boundaries and artifact checks are recorded in [docs/REVIEW.md](docs/REVIEW.md). The unpublished result remains Claimed.
