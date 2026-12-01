# End-to-end checkpoint — November 29, 2026

**Decision: park this question and move to an untouched problem.** The mathematical manuscript remains a complete research draft; the 89-target Lean packet remains explicitly partial. This checkpoint adds no formal target and makes no stronger verification claim.

Published checkpoint supplied by the coordinating agent: `1317439a230765571b45a1a6065fbba56cf46e6d` (PR #209). The all-size central-binomial estimate and normalized finite/countable local-mixture overlap are complete at the source-reviewed, uncompiled level. See COVERAGE.md for exact statements.

## What a complete proof still requires

| Interface | Concrete closure route | Why the current packet does not close it |
| --- | --- | --- |
| Actual TKF tree law | Define the published single-link word kernel, then recursive finite-tree kernels and ancestral-family labels. Prove normalization, factorization and equality with concatenated family observations. | No TKF edge kernel or tree experiment is defined in the current eight Lean modules. An arbitrary full-support family law would assume the missing model-specific conclusion. |
| Circulation coordinates | Use the explicit zero-return templates below; prove that a zero-divergence flow supported on the zero-appending tree vanishes, by decreasing-height induction. The template differences then supply an integral section. | Word-reader and boundary identities exist; the all-size coordinate construction and injection are not yet connected to them. |
| Tagged-law equality | On the actual countable triple law, define each extracted atom and residual, prove normalization, take the independent product over triples and push forward through concatenation. Then identify the unrevealed bits with the actual conditional shifted-binomial experiment. | Residual nonnegativity and the final mixture theorem exist, but not this equality of the TKF experiment with the tagged experiment. |
| Moments and good events | Prove stationary iid leaf letters conditional on length; random-length word-count mean/variance; conditional-moment contraction; tag-count moments and union bounds; explicit central-region thresholds. | The final theorem still takes the two good-event masses and arithmetic location bounds as visible hypotheses. |
| Asymptotic conclusion | Prove a common integer-box cardinality bound, recover the full spectrum/endpoints/lengths from projected counts, restore marker costs and mix over the geometric root-length window. | The finite/countable local overlap is proved; this model-level instantiation and equilibrium limit are not. |

These are several coupled model and probability constructions, not one missing inequality. Adding another isolated helper would not meet the user's request for a complete result. No Lean compilation was attempted.

## A useful route found: explicit templates without Euler tours

Fix the distinguished symbol `0`, let `w=K−1`, and use as tree edges all zero-appending edges whose tail is not `0^w`. The free coordinates are all K-words ending in a nonzero symbol and the all-zero loop.

For a free edge `e=v·c`, with `c≠0` and `|v|=w`, let `t(v)` be the number of trailing zeroes of `v`. Starting from state `0^w`, use

```text
u  = v · 0^w
u' = v · c · 0^(w+t(v)).
```

Both words return to `0^w`. Their shared prefix has identical rewards. After that prefix, `u` emits only zero-ending edges, including exactly `t(v)` all-zero loops. The word `u'` emits the single additional nonzero-ending edge `e`, then returns to zero in `w` steps and emits exactly `t(v)` all-zero loops. Thus their projected counts differ by exactly the coordinate vector of `e`. The all-zero-loop coordinate uses one additional zero. Appending arbitrarily many zeroes to both words preserves the difference, giving arbitrarily long witnesses.

This replaces the positive-circulation/Euler realization used in the manuscript. It is recorded as a future route, **not incorporated into the paper or formal target inventory**. An exploratory literal-word check passed for every such template with alphabet sizes 2, 3 and 4 and K from 1 through 6: **4,886 cases**. This finite check is not an all-size formal proof.

## Published background that could reduce the model work

The independent-link decomposition and explicit one-link descendant laws are stated in Ian Holmes, *Using evolutionary Expectation Maximization to estimate indel rates*, Bioinformatics 21 (2005), 2294–2300, §2.3, equations (2)–(3), [doi:10.1093/bioinformatics/bti177](https://doi.org/10.1093/bioinformatics/bti177), [open primary text](https://pmc.ncbi.nlm.nih.gov/articles/PMC7197704/). Defining the formal model by this published kernel could avoid constructing a continuous-time process from first principles. It would still require the new tree, word, tagging and observation identities above; citing the kernel does not establish those conclusions.

The pinned Mathlib source has general PMF/kernel/conditional-expectation infrastructure, but no ready-made TKF branching-word construction was found. Its simple-graph Euler-trail file explicitly lists the existence direction as unfinished; the explicit templates above avoid relying on that missing directed-multigraph theorem.

## Next action

The coordinating agent reassigned this agent to the untouched `rivas2008.2` question. The Fan paper, scope statements and 89-target packet remain available for future work; no solved status, full formal correspondence, kernel verification or external acceptance is claimed.
