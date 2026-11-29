# Pairwise sufficiency and exact information loss for three taxa

**Question:** `neyman1971.1` (1971): how much information is lost by replacing five three-species comparison-outcome counts by three pairwise differences, and which substitution mechanisms make that reduction sufficient?

**Status:** machine-verified draft, recorded as partial progress on the original question. The formal statements concern the five-category count experiment, with explicit symmetric-substitution applications. Exceptional fixed-length families with arbitrary zero supports remain beyond the stated converse.

[CI run 46273332465](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46273332465/job/141378923600) passed at commit `9a3a573e7bd769a9fd422ef854cc2a7b86efaed1`: Lean build, both axiom audits, strict comparison of all 11 Palomar statements and their definitions, independent NanoDa and Lean kernel checks, and the exact-arithmetic regression checks. The full audit checked 276 declarations, including the proved Solution; all use only `propext`, `Classical.choice`, and `Quot.sound`. Scientific novelty and manuscript fidelity have not received external human review.

## Results

- Exact fibre classification: count vectors with the same pairwise totals differ by an integer multiple of `(1,-1,-1,-1,2)`.
- Retaining any single category count recovers all five. Binary data lose no count information.
- The largest fibre at sample length `n` has exactly `floor(n/3)+1` elements. An explicit family attains the bound for every `n`.
- For every positive model family and every `n >= 3`, pairwise sufficiency is equivalent to constancy of `p0*p4^2/(p1*p2*p3)`.
- A polynomial criterion extends the classification to zero category probabilities: at every fixed `n >= 3` it requires only nonzero all-equal probability; uniform sufficiency over all sample lengths requires no support assumption.
- Exact conditional probabilities are a one-parameter exponential tilt on an explicitly enumerated fibre.
- Exact finite-sample information loss is a scalar times an outer product. An interior DNA example preserves local score information despite global nonsufficiency.

The general sufficiency and missing-information principles are classical. The draft identifies and credits that background; it does not claim to have invented them. Binary losslessness and multistate nonsufficiency are also background phenomena; the concrete examples provide explicit interior witnesses. The contribution is the complete classification, sharp fibre calculation, and exact quantity of lost information for the specified experiment. The project makes no claim about tree search for arbitrary taxon sets or the irrelevance of state-label information under nonexchangeable models.

## Files

- [Manuscript source](docs/paper.tex)
- [Rendered draft](docs/paper.pdf)
- [Lean definitions](lean/PairwiseInformation/Defs.lean)
- [Fibre and sufficiency proofs](lean/PairwiseInformation/Main.lean)
- [Boundary-support extension](lean/PairwiseInformation/Boundary.lean)
- [Exact conditional law and enumeration](lean/PairwiseInformation/Conditional.lean)
- [Sharp fibre-size bound](lean/PairwiseInformation/Size.lean)
- [Concrete substitution models](lean/PairwiseInformation/Concrete.lean)
- [Information loss](lean/PairwiseInformation/Information.lean)
- [Full and marginal score derivatives and nonnegativity](lean/PairwiseInformation/Fisher.lean)
- [Independent exact checks](checks/verify.py)
- [Palomar package](lean/palomar/PairwiseInformation/)

## Reproduce

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PairwiseInformation/comparator.json
cd ..
python checks/verify.py
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
```

The pinned toolchain is Lean 4.37.0-rc1 with the matching Mathlib release. `python lean/scripts/prepare_submission.py` regenerates the independent Challenge and proved Solution from the canonical definitions and theorem signatures. The solution library contains no intentional proof placeholders. The separate Palomar Challenge contains intentional theorem holes; Solution supplies the same statements with proofs. `Audit.lean` checks every library declaration and rejects axioms beyond Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.

The independent script uses exact rational arithmetic. It checks all 53,130 count vectors through length 20, actual rooted-state pruning for 2–8 states, normalized conditional distributions, and finite-sample information identities. These finite checks do not replace the arbitrary-length Lean proofs.

## Scope and review

For a symmetric state model with a uniform root, the five equality categories represent the state-label orbits. For other models, reducing labeled patterns to those five categories can itself discard additional information; the results here analyze the subsequent pairwise reduction. Model formulas, actual probability and log-likelihood derivatives, full and marginal score identities, and nonnegative finite information loss are stated explicitly in the formalization.

The Palomar metadata is self-assessed and records the AI-assisted provenance. No external author endorsement or human line-by-line review is claimed.
