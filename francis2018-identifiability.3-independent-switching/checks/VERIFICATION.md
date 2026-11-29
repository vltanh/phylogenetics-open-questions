# Verification record

Date: 2026-11-29.

## Completed

- Read the original Francis–Moulton accepted manuscript, particularly Sections
  3–7, through the public UEA manuscript.
- Checked current primary-source search results for the exact model and
  independent switching direction. No subsequent direct resolution was found
  in the targeted search; this is not an exhaustive priority certification.
- Searched repository PRs for `francis2018`; no matching PR was returned at
  selection.
- Reviewed the finite product identity, duality, perturbation, threshold,
  Bernoulli normalization, union bound, cumulative-XOR indexing, and uniform
  initial-support arguments.
- Checked relevant Mathlib APIs at exact commit
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, including `Fintype.prod_sum`,
  `Fintype.sum_prod_type`, `Finset.prod_le_prod₀`, and `Finset.abs_sum_le_sum_abs`.
- Ran `python checks/verify.py`: **passed**, with 9 actual RM target checks,
  300 finite-library target checks, and 101 explicit XOR histories.
- Ran `python checks/recover.py checks/example.json`: recovered source labels
  0 and 1 and rejected ordinary-tree label 2, with exact rational bounds.
- Generated matching Challenge/Solution declaration headers using
  `lean/scripts/sync_statements.py`; the Challenge imports theorem-free `Defs`.

- Independent review by another research agent found no substantive mathematical
  or model-scope flaw; the singleton-library/site-count boundary was clarified.
- Manuscript compiled with pdfLaTeX; all six pages rendered and visually checked.
- Palomar v0.4 metadata validated against the published JSON schema.

## Not performed

Lean compilation, kernel checking, the axiom-audit commands, and Palomar
comparison have not been run. The user requested a reviewed Lean draft without
compilation. The existence of a tactic proof in a source file is not recorded as
a successful kernel check. No `sorry`, `admit`, or custom axiom occurs in the
proof library/Solution; nine Challenge placeholders are intentional.

## Actual model check

The network has arcs `r→u, r→v, u→a, v→b, u→h, v→h, h→c`.
The unique reticulation is `h`. Its two displayed trees retain all vertices and
all degree-two subdivisions. The binary mutation probability is `1/10` per arc,
with a uniform root state. For every leaf pattern, the check sums every internal
state assignment. It compares this one-reticulation network to the ordinary
rooted tree `r→a, r→u, u→b, u→c`.

The complete two-site observation law is calculated both by the HMM recursion
and by exact score summation. Zero switching and positive switching `1/100000000`
are checked. General finite-library checks cover up to three independent
reticulations, unequal switch probabilities, and repeated emission labels.

## Source caution

In the accepted manuscript's proof of Theorem 6.1, the logarithmic display after
equation (8) bounds `log(a+b)` by `log(a)+log(b)`. This is not a valid inequality
for positive probabilities. The present argument uses direct nonnegative sums
and an explicit switch budget. This identifies a proof-step issue, not a
counterexample to the source theorem.

## Reproduction boundaries

The graph-to-emission construction and published graph reconstruction theorem
are not formalized. The draft's new numbered results and the Palomar targets
are the finite-law statements listed in the manuscript. The Python reference
estimator has not been verified by Lean. No empirical block-law confidence
interval or polynomial-time whole-network algorithm is claimed.
