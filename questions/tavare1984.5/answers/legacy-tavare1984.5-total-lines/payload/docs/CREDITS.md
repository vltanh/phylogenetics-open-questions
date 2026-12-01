# Credits

Simon Tavaré posed the question, drawing on Robert Griffiths' original distinction between a total family count and the count of reference-time families. G. A. Watterson gave a joint partition distribution in 1984. Further work by Griffiths and by Griffiths and Tavaré supplies the probabilistic background. OpenAI Codex developed the Wasserstein and truncation calculations, wrote the paper and Lean draft, and implemented separate count-based and labelled-partition calculations.


On December 1, 2026, integration review read the original question and the
primary Griffiths 2006 partition formula, checked the old/new versus total
count distinction, and preserved the original mathematical definitions and
intended theorem signatures. Proof repairs clear an already-used identity
before induction, restrict product simplification, avoid tactics after
closed goals and pass the geometric-series norm bound explicitly. One
whitespace correction prevents `0≤mass` from being read as the unrelated
Mathlib `≤m` relation followed by `ass`; it is applied in all three copies.
The pinned build, both configured kernels, exhaustive axiom audit, exact
companion checks, PDF and standalone package were refreshed. Timing and
cost were not tracked by phase. No human peer review, source-author
endorsement or external registry acceptance is claimed.

Griffiths (1980), Section 5, already gives the same total-founder count,
its finite-horizon mean and the pair-identity formula. These remain
published background; the direct mark calculation is a new presentation,
not a claim to have originated those laws.
