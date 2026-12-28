# Source and novelty audit

Audit dates: 2026-11-29 to 2026-11-30. The absence of a matching result is a bounded search
finding, not a guarantee of publication priority.

## Repository exclusion search

The shared audit examined all 286 repository PR records, all 307 remote heads, and the root
directory trees of every head, at starting main revision
`0960bcc7ac47dc7e28b8be676aaefecac5665507`. Both exact question identifiers and broader source
family/title/algorithm terms were used. No prior `penn2023.6` directory or attempt was found.
The 30 November exact-ID GitHub search returned only #376. A broad search also found
`penn2023.5` in PR #18. The reference
layout is `fischer2025-perfect.3-fixing-taxon-extremum`; its mathematical claims and automation
metadata are not reused. The complete family selection rationale is in `selection-audit.md`.

## Primary mathematical sources

1. M. J. Penn et al., *Leaping through Tree Space: Continuous Phylogenetic Inference for
   Rooted and Unrooted Trees* (2023), [DOI](https://doi.org/10.1093/gbe/evad213),
   [supplement-inclusive arXiv v4](https://arxiv.org/html/2306.05739v4).
   Equation (8) and supplementary Lemma 7 supply the expectation recurrence. The paper's
   coordinatewise approach gives the quoted quintic full-derivative bound; the supplement
   also discusses automatic differentiation and includes source-code pointers.
2. A. Griewank and A. Walther, *Evaluating Derivatives*, second edition, SIAM (2008),
   [DOI](https://doi.org/10.1137/1.9780898717761). Standard reverse differentiation explains
   why the scalar-objective full gradient can have constant-factor arithmetic overhead.
3. M. Blondel and V. Roulet, *The Elements of Differentiable Programming*,
   [Chapter 8, Section 8.6, Algorithm 8.8](https://diffprog.github.io/auto_diff.html).
   Reconstructing intermediate states using invertible layers is prior methodology.
   Our use of this principle is specialized to the GradME recurrence.

## Original author code: cubic AD was already available

The original [Neclow/GradME repository](https://github.com/Neclow/GradME) was inspected at
revision `852bff7e83f5bd8efc0d42f3e13edbca0e73ac9a` (2023-09-06):

- [`bme_jax/optim.py`](https://github.com/Neclow/GradME/blob/852bff7e83f5bd8efc0d42f3e13edbca0e73ac9a/bme_jax/optim.py),
  blob `eecdad223147d2e220b5e58162bfbb635305af1d`, calls
  `jit(value_and_grad(objective_log, argnums=0))`.
- [`bme_jax/loss.py`](https://github.com/Neclow/GradME/blob/852bff7e83f5bd8efc0d42f3e13edbca0e73ac9a/bme_jax/loss.py),
  blob `ede8eb94757cda0bd5525b791e2e86bf4699423e`, implements the forward recurrence with
  `lax.scan`.

Thus cubic arithmetic for the gradient is already implicit in the original implementation
and classical AD. This package does not present it as a new discovery.

## Current maintained implementation

The [Phylo2Vec repository](https://github.com/Neclow/phylo2vec) was inspected at then-current
main revision `e62aab30ae90120b7e9285a48bddce5130413f18` (2026-11-23):

- [`_gradme.py`](https://github.com/Neclow/phylo2vec/blob/e62aab30ae90120b7e9285a48bddce5130413f18/py-phylo2vec/phylo2vec/opt/_gradme.py),
  blob `9127c3928a595bb2edf1ea5a8a113a8764e0208a`, calls
  `jit(value_and_grad(gradme_loss))`.
- [`_gradme_losses.py`](https://github.com/Neclow/phylo2vec/blob/e62aab30ae90120b7e9285a48bddce5130413f18/py-phylo2vec/phylo2vec/opt/_gradme_losses.py),
  blob `50a892375c990bcb42d6894622836ec0210f69f3`, retains the forward scan; no explicit
  reversible custom VJP appears in the inspected GradME implementation.
- [Current documentation](https://phylo2vec.readthedocs.io/en/stable/README.html) describes
  the modern Rust-backed library. General library memory improvements are not evidence of
  this specific reversible GradME gradient; the actual optimizer source was also checked.

## Literature search and remaining novelty boundary

Queries covered the source title, DOI, GradME, Phylo2Vec, gradient complexity, reversible
recurrences, inverse differentiation, memory, and adjoints; targeted searches included
`"GradME" "adjoint"`, `"GradME" "memory"`, and `"GradME" "cubic"`.
The reviewed primary results and both author implementations did not supply the explicit
inverse-based full evaluator with the stated boundary and storage proof.

The claimed contribution is therefore narrow and concrete: the inverse
`E_old[i,j] = E_new[i,j] / (1 − (w_i+w_j)/2)`, its uniform nonzero bound, the resulting
explicit full reverse recurrence, and the quadratic-memory implementation. It supplies
one requested cost reduction, not a universal optimality theorem for question `penn2023.6`.
No original author has been contacted, and no endorsement is implied.
