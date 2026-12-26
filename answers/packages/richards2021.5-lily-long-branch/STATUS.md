# Status: Claimed

Question: `richards2021.5`, direct sequence-based species-tree inference, 2021.

## What is claimed

The requested type of sufficient criterion is obtained for the published 2021 Lily-Q quartet score defined by the MSC–Yule prior integral. Starting from any strictly positive MSC–JC quartet, sufficiently long finite extensions of two nonsister terminal substitution lengths make the wrong unrooted split receive posterior mass tending to one. The criterion includes the data-dependent beta estimate, both readings of its printed formula, and the sum over five rooted representations of each unrooted split.

The proof gives an explicit universal threshold, a strictly positive score gap and an open failure region. A separate rational interval certificate establishes a moderate example with matched true and inference parameters and a gap greater than 0.004.

## Meaning of Claimed

“Claimed” records a complete mathematical answer of the requested sufficient-criterion form, with agent review and supplied proof scripts. It does not mean peer reviewed, formally kernel checked, novelty certified, or accepted by Palomar.

The pinned Lean build passed, and all 39 Solution targets passed the axiom audit. Its process-to-formula boundary is explicit: actual MSC continuations are interpreted as discounted expectations, the strong law supplies empirical convergence, and sorting is continuous. The constructor and all subsequent bounds, score algebra and posterior convergence are formally supplied. See [FORMAL_SCOPE.md](docs/FORMAL_SCOPE.md).

## Remaining work outside this question's claimed criterion

- A necessary-and-sufficient characterization of all clock violations.
- Guarantees or failure regions for arbitrary larger-tree assembly methods.
- Other prior choices, relaxed-clock corrections, non-JC substitution models, and individual software releases.
- Lean elaboration/kernel/Comparator/NanoDa verification and independent human review.

These are not premises silently left open in the sufficient-criterion proof. The claim is expressly restricted to the published defining-integral quartet procedure and the sampling regimes with empirical frequency convergence.
