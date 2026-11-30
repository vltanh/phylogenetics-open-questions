# Verification record

**Result status: Claimed. Lean status: source-reviewed draft, uncompiled.**

## Executed checks

`python checks/verify.py` passed exact rational checks using `fractions.Fraction` throughout:

| Check family | Count |
| --- | ---: |
| Exhaustive realized paths of lengths 1–4 on four support points | 340 |
| Random finite weighted-star paths | 600 |
| Positive-gap sharp families | 77 |
| Zero-gap sharp families | 4 |
| Arbitrary weighted merge hierarchies | 160 |
| Invalid-input rejection cases | 8 |

The checker independently computes the finite Fréchet objective and its star-tree mean,
tests the universal lower model at additional query points, checks the quadratic error
inequality, verifies coupling marginals and cost, checks square-root-free decisions,
and tests the metric-query and sparse-plan size bounds. The package stores the execution
receipt in `checks/verification-results.json`. A distinct parent-agent implementation also
checked 1,500 random weighted-star paths and 12 sharp fixtures with optimal star transport
computed from edge cuts; its receipt is `checks/independent-mean-check.json`.

The source synchronization check verifies all 43 selected Challenge theorem signatures and
shared definitions against canonical sources, and checks the complete independent Solution
replay. The proof-development sources have zero `sorry`, `admit`, or new `axiom` declarations;
only the Challenge's deliberate theorem placeholders are present. Metadata was validated
against the official v0.4 schema included under `checks/`. The hash manifest and deterministic
ZIP were checked against current source bytes and ZIP integrity.

The paper was built with pdfLaTeX, rendered with Poppler, and every page visually inspected.
The final PDF has five pages. Equations, proof endings, the statement table, and all six
bibliography entries are legible and contained within the page. There are no overfull-box
warnings. Underfull warnings in the original table layout were addressed with ragged-right
columns. Build by running pdfLaTeX twice on `docs/paper.tex` from `docs/`.

## Mathematical/source review

The authoring agent and parent agent independently derived the key inequality
`2r² <= g+2rw`, reviewed the finite-input interpretation of the source question, checked
the tripod extremizer and its transport dual witness, and checked the online credit.
The review explicitly guarded against treating the variance bound as an assumed conclusion,
allowing negative tripod radii in a mean claim, or silently applying fixed-budget probability
guarantees at random stops. The package explains the scalar limit and the cited probabilistic
bridge separately.

Relevant APIs were checked in pinned Mathlib source, including finite sums, real square-root
identities and continuity, and real algebra tactics. The project declares its noncomputable
real definitions explicitly. Source inspection does not guarantee tactic elaboration.

## Not executed or claimed

No Lean compilation or elaboration, kernel checking, runtime axiom audit, Comparator/NanoDa
execution, external Palomar submission, or human peer review occurred. The named axiom audit
and comparator configuration are prepared artifacts, not execution receipts. The metadata's
zero proof-hole count is a source count and excludes the deliberate Challenge placeholders.

The standard CAT(0) foundations and BHV realization remain explicit external mathematics.
These exact tests do not prove the general CAT(0) result, which is supported by the paper and
matching draft proof. The Python accumulator requires exact rational-valued oracles; a general
BHV geodesic implementation and verified interval-oracle integration remain outside its scope.
Literature searches establish bounded evidence only, and no original source author was contacted.
