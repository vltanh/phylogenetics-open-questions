# Root-trapping blobs with arbitrarily many star-core attachments

**Partial result for `ane2024.1`; the general conjecture remains open.** Under independent lineage inheritance, root-trapping two-boundary blobs are non-anomalous when their shared ancestral core is a star. The number of attachment populations and the complexity and nonnegative lengths of the two exclusive descendant funnels are unrestricted.

The [paper](docs/paper.tex) gives the complete argument and its formalization boundary. The [Lean project](lean/RootBlob/Main.lean) is a fully written, **uncompiled proof draft**. The Palomar package is prepared for checking, not represented as already validated or submitted.

## Result

Let `g,d` be the two exit probability vectors and let `r_i = 1-exp(-t_i)` be the two-lineage coalescence probability on star edge `i`. Define

\[
A=\sum r_i g_i^2,\quad B=\sum r_i d_i^2,\quad C=\sum r_i g_i d_i,
\quad L=\sum r_i(g_i-d_i)^2.
\]

The quartet probability with zero coalescence lengths in the funnels is

\[
q=\frac13+\frac23(L-AB+C^2),\qquad
q-\frac13=\frac23\bigl((1-A)L+(C-A)^2\bigr)\ge0.
\]

This needs `O(m)` arithmetic operations for `m` attachments. A coupling shows that allowing coalescence inside the disjoint funnels can only increase the displayed-quartet probability. For a concrete three-attachment example the exact probability is `593/1458`, strictly above `1/3` by `107/1458`.

The source's Appendix B assumes at most two attachments. This result permits arbitrarily many attachments by restricting the common core to a star. It does **not** cover arbitrary core trees, core networks, or the full correlated-inheritance model.

## Network and metric scope

The model is realizable by a root with `m` attachment children, each feeding two separate hybrid funnels ending in two taxon pairs. Binary hybrid chains realize arbitrary positive exit vectors. A binary refinement of the core star can use zero-length edges, permitted by the original article's definition of metric networks. The theorem allows arbitrary positive lengths in the funnels and arbitrary nonnegative lengths of the star edges. It does not assert the same result for every positive-length binary core refinement; strict examples persist in a neighborhood by continuity, with no uniform perturbation radius claimed.

## Exact paper–Lean map

| Paper result | Lean declaration |
| --- | --- |
| Finite allocation formula simplifies to four moments | `allocationCF_eq_starCF` |
| Sum-of-squares identity | `certificate_identity` |
| Nonnegative excess for every finite attachment set | `allocationCF_nonanomalous`, `starCF_nonanomalous` |
| Quantitative margin; strictness; identical-law boundary | `starCF_lower_bound`, `starCF_strict`, `identical_exits` |
| Finite conditional-iid mixtures | `mixture_nonanomalous` |
| Pointwise coupling implies expectation comparison | `coupling_monotone` |

**Formalization boundary:** Lean starts from the explicitly defined finite allocation polynomial. The manuscript derives that polynomial from all occupancy types of the four-label star coalescent. That probability-space derivation, the network graph interpretation, the path propagation, the process coupling, and continuity are not formalized. `coupling_monotone` proves only the finite weighted-sum comparison, with its pointwise premise explicit. The paper does not claim those bridges were checked by Lean.

## Checks and submission package

```sh
python3 checks/verify.py
python3 lean/scripts/check_package.py
cd lean
lake update
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RootBlob/comparator.json
```

Only the Python checks were run for this draft. [The exact-enumeration results](checks/results.json) record 2,895 parameter cases. Lean, the axiom audit, Comparator, and NanoDa were not run. The independent `m^4` enumeration checks the coalescent occupancy kernel against the `O(m)` formula; it is not a search over all networks.

The submission project path is `ane2024.1-root-blob-anomaly/lean`. [Challenge](lean/palomar/RootBlob/Challenge.lean), [Solution](lean/palomar/RootBlob/Solution.lean), [Comparator configuration](lean/palomar/RootBlob/comparator.json), and [metadata](lean/palomar/RootBlob/formalization.yaml) are included. Intentional `sorry`s occur only in the Challenge. No claim of Palomar acceptance or actual submission is made.

## Remaining question

Conjecture 6 requires the positivity bound for arbitrary common cores. Their kernel is not the star kernel. No proof of that extension or of the general `3_2`-cycle conjecture (`ane2024.2`) is supplied here.

Source: Ané, Fogg, Allman, Baños and Rhodes (2024), [doi:10.1007/s00285-024-02050-7](https://doi.org/10.1007/s00285-024-02050-7), Conjecture 6 and Appendix B. [Author-hosted paper](https://jarhodesuaf.github.io/papers/Anomalous%20Networks.pdf).

Prepared with OpenAI ChatGPT at the user's direction. No human review is claimed. Apache-2.0, following the repository license.

[Draft paper](docs/paper.pdf)
