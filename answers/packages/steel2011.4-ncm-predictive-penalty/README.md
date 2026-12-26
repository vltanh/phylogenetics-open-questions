# Predictive log loss with no common mechanism

With one observation per site and one independent replicate of the
same site mechanism, the unrestricted symmetric no-common-mechanism
fit can have infinite expected predictive log loss despite a finite
AIC score. A positive fitting box gives finite loss, and the risk
can diverge logarithmically as the lower edge-length bound shrinks.
A strictly positive affine example gives identical training laws
under two parameter priors with different mean predictive risks.
[Question steel2011.4](../../../questions/steel2011.4.json)

- [Paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Likelihood and scoring code](code/ncm.py) and [verification](VERIFICATION.md)
- [Source audit](SOURCE_AUDIT.md) and [Lean scope](lean/palomar/NCMAIC/formalization.yaml)
- [Standalone source archive](submission.zip) and [SHA-256](SHA256SUMS)

Run the checks from the package directory with Python 3.10 or later.

    python -B checks/verify.py
    python -B checks/independent.py

The likelihood routines use exact rational fidelities. Predictive
log loss and the replicated binomial checks use numerical logarithms.
With genuine paired observations, the cross score estimates the
risk of fitting one observation per site. In the binary two-taxon
model, the per-site parameter-count correction is recovered when
the number of fitting and test replicates per site grows and the
true mismatch probabilities remain in a compact interior interval.

Mike Steel posed the question. The-Anh Vu-Le directed the work.
OpenAI Codex contributed the mathematics, code, checks and formalization.
