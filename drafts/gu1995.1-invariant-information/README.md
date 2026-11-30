# Gu1995.1: invariant-site information at small gamma shape

**Question status: Partial. Scoped mathematical result: Claimed.**

For a JC4 DNA tripod with known positive pendant lengths, the efficient per-site Fisher information for the invariant fraction, with continuous gamma shape unknown, satisfies

\[
I_{\rm eff}\sim\frac{\alpha C}{w\log^3(1/\alpha)},\qquad
I_{\rm known}\sim\frac{15\alpha\log(1/\alpha)}{16w}.
\]

Here `w = 1 − invariant fraction`, `s = (x+y,x+z,y+z)`, `T=x+y+z`, and

\[
C=3\sum_{i=1}^3(\log s_i-\overline\ell)^2
  +\frac{18}{5}(\log T-\overline\ell)^2,\quad
\overline\ell=\frac13\sum_i\log s_i.
\]

Thus estimating shape costs a fourth power of `log(1/alpha)` in relative Fisher efficiency. The coefficient has the sharp lower bound `(18/5) log(3/2)^2`, attained exactly when all three pendant lengths are equal. The result applies to the full labeled site-pattern observation. It follows from a proved finite-spectral information theorem, with the gamma expansions derived analytically and their shape derivatives verified.

## What is and is not answered

Gu, Fu and Li's broad request for accurate invariant-fraction estimation is **partially answered in existing literature**: capture–recapture estimation, continuous-model identifiability under stated conditions, and improved optimization for discrete-gamma models already exist. This contribution quantifies the singular small-shape information loss. It does not claim to invent invariant-site estimation or to solve general unknown-tree estimation.

The model uses continuous Gamma(shape=alpha, rate=alpha), known fixed JC4 branch lengths, a uniform root, and one common rate per site. Physically `0 < w < 1`. The formal analytic theorems allow any fixed `w > 0`; their physical specialization is stated in the paper. No discrete-category theorem, uniform finite-sample guarantee, minimax lower bound, or efficient estimator is claimed.

Related repository work on `allman2008-gamma.1` and `.3` already studies joint identification and estimation. The audit distinguishes its fixed-interior and compact-domain sampling results from this boundary-information calculation. No prior approach to the exact `gu1995.1` row or this specific small-shape information limit was found in the recorded audit. See [the audit](docs/literature-audit.md).

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Paper / Lean statement map](docs/statement-map.md), covering all 41 independent targets.
- Canonical Lean source in [lean/InvariantInfo](lean/InvariantInfo).
- Independent [Challenge](lean/palomar/InvariantInfo/Challenge.lean), [Solution](lean/palomar/InvariantInfo/Solution.lean), strict [comparator configuration](lean/palomar/InvariantInfo/comparator.json), and official-v0.4 [metadata](lean/palomar/InvariantInfo/formalization.yaml).
- [Submission instructions](PALOMAR.md), deterministic [submission ZIP](submission/gu1995.1-invariant-information.zip), manifest, and checksum.
- [Verification report](checks/report.json) from exact symbolic and static source checks; [review status](STATUS.md).

## Verification boundary

This is a **source-reviewed Lean draft**, not a kernel-verified formalization. No Lean compilation, kernel axiom audit, or Palomar comparator execution was run. There are no proof holes in the canonical development or Solution; the 41 intentional holes are confined to the independent Challenge. Static checks compare every target statement and the copied definitions, validate official metadata, and check exact polynomial identities independently. They do not establish Lean elaboration or kernel acceptance.

The gamma density integral is standard modeling background: the formal law starts from the explicit transform `(1+s/alpha)^(-alpha)`. The JC transition polynomial, Laplace substitution, normalization, full-label likelihood and Fisher reduction, true derivatives, limiting theorem, and sharp coefficient bound are formal targets. The asymptotic result is not assumed in a definition or hypothesis of the final theorem.

## Reproduce the checks

```bash
python3 checks/verify.py
python3 checks/package.py --check
```

The Python checks require `sympy`, `mpmath`, `PyYAML`, and `jsonschema`. For a later formal submission, follow [PALOMAR.md](PALOMAR.md); the Lean toolchain and Mathlib revision are pinned to the reference layout. This directory follows `fischer2025-perfect.3-fixing-taxon-extremum` and uses the repository's Apache-2.0 license.

Draft developed and reviewed by GPT-6 Astra Pro agents. The paper is prepared for the repository maintainer; no human endorsement, review, or successful machine proof check is asserted.
