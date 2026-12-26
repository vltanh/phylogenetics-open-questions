# Gu1995.1: invariant-site information at small gamma shape

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The spectral law requires positive frequencies, eventual positive class masses and explicit derivative remainders. The tripod specialization supplies these and the positive coefficient. The calculation is per site on a fixed positive-length JC tripod at fixed active fraction. It is neither a uniform moving-parameter bound nor an estimator risk theorem.

**Partial result for the JC4 tripod.**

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

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Paper / Lean statement map](docs/statement-map.md), covering all 41 independent targets.
- Canonical Lean source in [lean/InvariantInfo](lean/InvariantInfo).
- Independent [Challenge](lean/palomar/InvariantInfo/Challenge.lean), [Solution](lean/palomar/InvariantInfo/Solution.lean), strict [comparator configuration](lean/palomar/InvariantInfo/comparator.json), and official-v0.4 [metadata](lean/palomar/InvariantInfo/formalization.yaml).
- [Submission instructions](PALOMAR.md), deterministic [submission ZIP](submission/gu1995.1-invariant-information.zip), manifest, and checksum.
- [Verification report](checks/report.json) from exact symbolic and static source checks; [review status](STATUS.md).

## Verification boundary

The independent checker compares definitions and target statements, validates metadata and checks the polynomial identities symbolically.

The gamma density integral is standard modeling background: the formal law starts from the explicit transform `(1+s/alpha)^(-alpha)`. The JC transition polynomial, Laplace substitution, normalization, full-label likelihood and Fisher reduction, true derivatives, limiting theorem, and sharp coefficient bound are formal targets. The asymptotic result is not assumed in a definition or hypothesis of the final theorem.

## Reproduce the checks

```bash
python3 checks/verify.py
python3 checks/package.py --check
```

The Python checks require `sympy`, `mpmath`, `PyYAML` and `jsonschema`. See [local verification](PALOMAR.md) for the pinned Lean project.
