# A sharp rate-uniform threshold for QuartetSuite

**Question:** `yang2014-quartetbased.3` (Yang et al., 2014).
**Status:** **Partial** answer; mathematically reviewed, uncompiled Lean proof drafts.

The source filters nontrivial splits whose weight is smaller than **c percent of the average trivial full-split weight**. For a JC quartet whose pendant lengths are `(a,a,b,b)` within its two true cherries, with `a,b,s > 0`, this package proves the complete family classification:

> A single percentage works at every positive mutation rate if and only if `s ≥ (a+b)/6`. The only possible percentage is **100/3**.

The equal-pendant result `s ≥ t/3` is the special case `a=b=t`. Both comparisons are strict at every finite positive rate, including the boundary. The normalizer uses the actual minimum of all three candidates at each leaf; its minimizing candidate may switch as the two cherry lengths differ. A degree-26 polynomial certificate with 299 positive coefficients handles that switch.

Sufficiency survives arbitrary finite nonnegative mixtures of admissible paired-cherry laws on the same true split, even when different components have different minimizing trivial-weight candidates. The proof takes those minima **after** mixing.

The package also supplies the exact pointwise threshold interval, deterministic perturbation bounds, and an arbitrary unequal-pendant example where the analogous mean-pendant condition holds but no threshold isolates the true split. The overall source question remains **Partial**: larger networks, arbitrary pendant lengths beyond equal pairs within the cherries, and non-JC models are unclassified.

## Deliverables

- [Paper source](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Definitions](lean/RateThreshold/Defs.lean), [literal JC calculations](lean/RateThreshold/Model.lean), [polynomial separation](lean/RateThreshold/Separation.lean), [sharp rate classification](lean/RateThreshold/Rates.lean), and [mixtures and robustness](lean/RateThreshold/Mixtures.lean).
- Paired-cherry extension: [literal model](lean/RateThreshold/BalancedModel.lean), [positive certificate](lean/RateThreshold/BalancedCertificate.lean), [separation](lean/RateThreshold/BalancedSeparation.lean), [all-rate iff](lean/RateThreshold/BalancedRates.lean), and [mixtures with post-mixture minima](lean/RateThreshold/BalancedMixtures.lean).
- [Exact calculator](checks/calculator.py), [independent checks](checks/verify.py), [research record](RESEARCH.md), [verification record](VERIFICATION.md).
- Independent Palomar Challenge/Solution targets, pinned Lean project, v0.4 metadata and [submission instructions](SUBMISSION.md).

## Reproduction

```sh
python checks/verify.py
python checks/verify_balanced.py
python checks/balanced_certificate.py
python checks/calculator.py --jc 1/8 1/2
python checks/calculator.py --jc-cherries 1/2 1/4 3/5
python checks/calculator.py --fasta four_sequences.fasta
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The calculator uses exact fractions. The FASTA input must contain exactly four fully observed, equal-length DNA sequences. It reports actual weights and the open lower/closed upper percentage interval that isolates each candidate split. An empty interval means no common threshold isolates that candidate on those data; it is not by itself a biological topology test.

## Verification boundary

All proof-library and Solution sources are complete proof-script drafts without admissions or custom axioms. They have been compared against the manuscript and inspected against the pinned Mathlib source. **Lean elaboration, compilation, kernel checking, runtime axiom audits, Comparator and NanoDa have not run.** Intentional Challenge holes state the targets. No Palomar submission, acceptance, human expert review or original-author endorsement is claimed.

The original paper's empirical choice `c=10` was tested at particular parameters. This result characterizes a universal-in-rate requirement and does not contradict those reported experiments.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex developed the proof, code and manuscript; coordinating-agent review independently reconstructed the site-law formulas. Apache-2.0, as in the repository.

## Complete submission bundle

- [submission.zip](submission.zip): manuscript, proof drafts, pinned project, checks, and Palomar inputs.
- [manifest.json](manifest.json) and [submission.sha256](submission.sha256): source-file and archive checksums.
- Run `python checks/static_review.py` for the independent package consistency checks and `python checks/package.py` to regenerate the archive.

The archive is prepared for submission; no external submission or kernel verification is claimed.
