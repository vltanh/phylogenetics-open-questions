# A normalized ancestral prior for diploid–allotetraploid histories

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The targets use event densities and a paired-parent chart. Reweighting is restricted to counts with positive original mass and preserves conditionals at positive target mass. The normalization concerns ranked backward histories with fixed sampled taxa and at least one sampled diploid. A forward diversification model with extinction and incomplete sampling requires further choices.

**Status: Partial.** Primary question: `jones2013.3`. The repeated question
`jones2017-bayesian.1` is treated as the same problem. Suggested PR label: `Partial`.

This package constructs an exact normalized **substitute prior** on ranked ancestral
histories with fixed labelled samples of at least one diploid and any number of
tetraploids. It supplies continuous densities, all dimension constants, an exact
hybrid-count distribution, a donor-orientation correction, and arbitrary supported
hybrid-count recalibration. It does not normalize the published AlloppNET density.

The original forward diversification problem remains open in the scope described
below. The general AlloppNET question remains open.

## Result

From a backward state with `d` diploid and `t` tetraploid lineages, each unordered
diploid pair merges at rate `λa`, each unordered tetraploid pair at rate `2λ`, and
each tetraploid becomes two diploid donor feet at rate `λθ`, where all three
parameters are positive. The process stops at `(1,0)`.

The decreasing potential `d + 3t` proves finite termination. With `H` origins, a
history has `d₀ + t₀ + 2H − 1` continuous gap coordinates. Its density is

\[
\prod_j \lambda c_j\exp\{-\lambda q(d_j,t_j)x_j\},\qquad
q(d,t)=a\binom d2+2\binom t2+\theta t,
\]

where each concrete indexed event has `cⱼ ∈ {a,2,θ}`. Summing over all finite
histories and integrating over positive gaps gives exactly one.

The hybrid-count mass is the **classical Ewens count law**

\[
p_t(h)=\frac{{t\brack h}\theta^h}{\theta(\theta+1)\cdots(\theta+t-1)}.
\]

It is independent of `a`, `λ`, and the number of sampled diploids. For `t>0`, every
count `1,…,t` has positive mass; for `t=0`, the count is zero. This distribution is
credited to the existing sampling/killed-coalescent theory, not claimed as new.

In the specified ranked paired-parent chart, forgetting donor marks contributes
the exact multiplier `2^(H−s)`, where `s` is the number of sibling donor-foot pairs.
Using `2^H` indiscriminately would overcount those pairs. Replacing the density by
`f × π(H)/pₜ(H)` gives any chosen supported count law `π` while retaining the
conditional history law in classes of positive target mass. A density is scored in linear arithmetic time given the event order and paired-parent
chart; the count masses use quadratic arithmetic time
and linear memory.

## Files

| Path | Purpose |
|---|---|
| `docs/paper.tex`, `docs/paper.pdf` | Manuscript with proofs, source boundaries, and formal correspondence |
| `lean/AlloppPrior/` | Definitions and  proofs |
| `lean/palomar/AlloppPrior/Challenge.lean` | Independent definitions and intentional theorem holes |
| `lean/palomar/AlloppPrior/Solution.lean` | Independent full proof source; imports only Mathlib |
| `lean/palomar/AlloppPrior/comparator.json` | Comparator targets and anticipated standard-axiom whitelist |
| `lean/palomar/AlloppPrior/formalization.yaml` | v0.4 metadata with review status |
| `checks/prior.py` | Exact count recurrence, enumerator, graph decoder/inverse, quotient, and density scorer |
| `checks/verify.py` | Independent exact-rational finite checks |
| `checks/repository_audit.json` | Repository/PR search snapshots supplied by the coordinating audit |
| `SOURCE_AUDIT.md` | Literature, implementation, and repository audit; novelty limits |
| `SUBMISSION.md` | Reproduction and Palomar handoff instructions |
| `submission/` | Deterministic archive, payload manifest, and checksum |

## Checks

The synchronization test compares definitions, theorem statements, proof bodies and the metadata schema. Exact checks cover total mass, dimensions, count coefficients, the decoder and its inverse, orientation fibres, positivity and supported count recalibration.

The Lean graph boundary is the explicit indexed-history and paired-parent-vector
chart. The arbitrary graph datatype, Python decoder refinement, and BEAST storage
mapping are not mechanized. The paper states this boundary.

## Remaining scope

The samples are fixed and labelled, with `d₀≥1`; all rates are positive. This prior
has no forward birth–death–extinction or incomplete-sampling interpretation.
Higher ploidy, fossil samples, the optional AlloppNET restriction that both root
children have sampled diploid descendants, and suppressed parallel-edge models
are outside it. Sibling donor feet are permitted and their parallel incidences are
retained. A full posterior sampler still needs likelihood integration, reversible
jump proposals, their Jacobians, and empirical prior-sensitivity/mixing work.

The 2018 homoploid prior already answers a related subcase. A 2026 allopolyploid
birth–death–reticulation preprint was located, but its full text was unavailable in
this audit. We make no priority claim against results in that inaccessible text.
The remaining original question and these limitations are why the result is
marked **Partial**.

## Reproduction

From this directory, using Python 3:

```sh
python checks/verify.py
python lean/scripts/sync_and_audit.py
python checks/package.py
```

Metadata validation additionally uses PyYAML, jsonschema, and the official v0.4
schema; see `SUBMISSION.md`. Paper generation uses `pdflatex` twice. Lean and
Mathlib versions are pinned in the project and lockfile.
