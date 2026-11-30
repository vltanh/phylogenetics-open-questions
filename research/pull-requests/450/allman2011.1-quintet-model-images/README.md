# Exact nonlinear membership for quintet coalescent distributions

**Question:** `allman2011.1` · **Catalogue status:** **Partial** · **This result:** **Claimed**

This directory gives necessary and sufficient conditions for the full fifteen-category unrooted gene-tree distribution of every rooted binary five-taxon species-tree shape under the multispecies coalescent, with one gene copy per species. It treats positive finite lengths, finite nonnegative lengths, and the endpoint extension allowing infinite lengths. The result includes exact reconstruction, every fixed-shape boundary fibre, and an exact-rational classifier over all 105 labelled rooted quintets.

## Literature already answers part of the question

The forward formulas and positive-parameter identifiability are from [Allman–Degnan–Rhodes (2011)](https://doi.org/10.1007/s00285-010-0355-7). [Their 2018 paper](https://doi.org/10.1007/s11538-017-0363-5) computes split-probability ideals; [Cummings et al. (2026)](https://arxiv.org/abs/2608.03544) computes quintet-distribution ideals and explicitly leaves stochastic-image inequalities for further work. This package completes those physical-domain conditions for trees. It does not claim a previously computed ideal as new. See [RESEARCH.md](RESEARCH.md) for the repository and primary-literature audit.

## Main characterization

The paper defines explicit linear decoders and affine encoders for each shape. First require the full vector to equal the encoding of its decoded coordinates. In the endpoint-extended model, the remaining conditions are:

| Rooted shape | Necessary and sufficient coordinate conditions |
| --- | --- |
| Balanced `(((a,b),c),(d,e))` | `0 ≤ X,R ≤ 1`, `M = XR`, `XR³ ≤ N ≤ XR` |
| Caterpillar `((((a,b),c),d),e)` | `0 ≤ X,Y ≤ 1`, `M = XY`, `N = MY²`, `0 ≤ P ≤ N` |
| Pseudocaterpillar `(((a,b),(d,e)),c)` | `0 ≤ X,Y ≤ 1`, `M = XY`, `0 ≤ P ≤ M` |

For balanced trees, `Y = sqrt(N/(XR))` and `Z = R/Y` recover parameters whenever `XR > 0`. For the other shapes, `W = P/N` or `W = P/M`, where `W = exp(-6z)`. Explicit zero-denominator cases complete the proof. The paper specifies the finite and strictly positive variants. Two normalized, strictly positive counterexamples show why the published linear equalities and strict probability orders alone are insufficient; one lies on the unrestricted real parameterization but outside its physical domain.

## Deliverables

- [Draft paper](docs/paper.pdf) and [TeX source](docs/paper.tex).
- [Lean proof library](lean/QuintetImages), with 33 matched public targets and complete source-reviewed proofs.
- [Palomar package](lean/palomar/QuintetImages), independent Challenge/Solution modules, comparator configuration and v0.4 metadata.
- [Exact classifier](checks/classify.py), [independent Kingman-history oracle](checks/kingman.py), [verification results](checks/results.json), and [verification boundaries](VERIFICATION.md).
- [Submission archive](submission.zip), [archive checksum](submission.sha256), and [file manifest](MANIFEST.sha256).

## Reproduce the mathematical and package checks

From this directory, using Python 3 with the packages pinned in `checks/requirements.txt`:

```sh
python checks/verify.py
python checks/check_package.py
python checks/package.py
```

The classifier itself uses only the Python standard library:

```sh
python checks/classify.py checks/examples/balanced.json --shape all --domain positive
python checks/classify.py checks/examples/algebraic-false-positive.json --shape balanced
```

Input is a JSON array of fifteen probabilities, or an object with a `probabilities` field. Use rational strings such as `"1/15"` for exact input. Coordinate order is given in the paper and `checks/model.py`. Rejections include a violated equality or inequality; accepted regular points include certified rational survival-factor intervals. Printed logarithmic lengths are approximate. Exact membership does not supply a statistical goodness-of-fit test for noisy empirical frequencies.

## Formal status and remaining work

All numbered deterministic paper claims are matched by complete Lean source drafts. Independent agents reviewed the mathematics and Lean source; **no Lean compilation, kernel verification, runtime axiom audit, Comparator or NanoDa run has occurred**. Challenge holes are intentional; implementation and Solution contain no admissions or added axioms. The published MSC probability maps are explicit cited input, independently checked by a separate history enumeration, rather than rederived in Lean probability theory.

The larger-taxon nonlinear characterization and calibrated statistical fitting remain open. Boundary fibres are for each fixed shape; rootings may coincide at contracted zero-length edges. No Palomar submission or acceptance is claimed.
