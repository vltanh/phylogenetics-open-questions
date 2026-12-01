# Pairwise sufficiency and exact information loss for three taxa

**Question:** `neyman1971.1` (1971): how much information is lost by replacing five three-species comparison-outcome counts by three pairwise differences, and which substitution mechanisms make that reduction sufficient?

**Status:** machine-verified draft with a complete sufficiency classification for the original five-category count experiment, including every sample length and arbitrary zero supports. Exact conditional laws, relative entropy, and Fisher information quantify the information discarded. The package includes a verified, executable direct enumeration algorithm.

[CI run 46278233899](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46278233899/job/141394341834) passed at commit `6b7d442cb256e1449ec4209764e4e48ec8a8b567`: Lean build, both axiom audits, strict comparison of all 24 Palomar statements and their definitions, independent NanoDa and Lean kernel checks, exact-arithmetic regression checks, and the executable enumeration command. The full audit checked 360 declarations, including the proved Solution; all use only `propext`, `Classical.choice`, and `Quot.sound`. The [paper build](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46278233899/job/141394341869) also passed. Scientific novelty and manuscript fidelity have not received external human review.

## Results

- Exact fibre classification: count vectors with the same pairwise totals differ by an integer multiple of `(1,-1,-1,-1,2)`.
- Retaining any single category count recovers all five. Binary data lose no count information.
- Every fibre has exactly `min(b,c,d) + min(a,floor(e/2)) + 1` elements. Summary-only endpoint formulas decide feasibility and enumerate precisely the compatible vectors. The largest fibre at length `n` has `floor(n/3)+1` elements, attained for every `n`.
- For every positive model family and every `n >= 3`, pairwise sufficiency is equivalent to constancy of `p0*p4^2/(p1*p2*p3)`.
- For arbitrary nonnegative families at every fixed `n >= 3`, each model pair must satisfy the polynomial equation `(p1*p2*p3)*(q0*q4^2) = (q1*q2*q3)*(p0*p4^2)`, or have disjoint positive supports with `3` not dividing `n`. This is necessary and sufficient. For `n < 3`, all families are sufficient. A normalized example exhibits the divisibility exception exactly.
- Actual conditional probabilities agree across model pairs exactly when the likelihood cross-product criterion holds, including zero supports. For positive models, the conditional law is a one-parameter exponential tilt. Its relative entropy has an explicit scalar formula, and the full relative-entropy loss is the expected conditional relative entropy.
- Exact finite-sample information loss is a scalar times an outer product. An interior DNA example preserves local score information despite global nonsufficiency.

The general sufficiency and missing-information principles are classical. The draft identifies and credits that background; it does not claim to have invented them. Binary losslessness and multistate nonsufficiency are also background phenomena; the concrete examples provide explicit interior witnesses. The contribution is the complete classification, sharp fibre calculation, and exact quantity of lost information for the specified experiment. The project makes no claim about tree search for arbitrary taxon sets or the irrelevance of state-label information under nonexchangeable models.

## Files

- [Manuscript source](docs/paper.tex)
- [Rendered draft](docs/paper.pdf)
- [Lean definitions](lean/PairwiseInformation/Defs.lean)
- [Fibre and sufficiency proofs](lean/PairwiseInformation/Main.lean)
- [Polynomial boundary criterion](lean/PairwiseInformation/Boundary.lean)
- [Complete fixed-length classification with arbitrary zero supports](lean/PairwiseInformation/BoundaryFixed.lean)
- [Actual conditional-distribution bridge](lean/PairwiseInformation/ConditionalBoundary.lean)
- [Exact conditional law and enumeration](lean/PairwiseInformation/Conditional.lean)
- [Exact fibre cardinality, feasibility, and direct enumeration](lean/PairwiseInformation/FibreExact.lean)
- [Sharp fibre-size bound](lean/PairwiseInformation/Size.lean)
- [Conditional relative entropy and the exact chain rule](lean/PairwiseInformation/RelativeEntropy.lean)
- [Concrete substitution models](lean/PairwiseInformation/Concrete.lean)
- [Information loss](lean/PairwiseInformation/Information.lean)
- [Full and marginal score derivatives and nonnegativity](lean/PairwiseInformation/Fisher.lean)
- [Executable Lean enumeration command](lean/scripts/Enumerate.lean)
- [Independent exact checks](checks/verify.py)
- [Palomar package](lean/palomar/PairwiseInformation/)

## Reproduce

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lean --run scripts/Enumerate.lean 3 2 2 2
lake env lake comparator --config=palomar/PairwiseInformation/comparator.json
cd ..
python checks/verify.py
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
```

The pinned toolchain is Lean 4.37.0-rc1 with the matching Mathlib release. `python lean/scripts/prepare_submission.py` regenerates the independent Challenge and proved Solution from the canonical definitions and theorem signatures. The solution library contains no intentional proof placeholders. The separate Palomar Challenge contains intentional theorem holes; Solution supplies the same statements with proofs. `Audit.lean` checks every library declaration and rejects axioms beyond Lean's standard `propext`, `Classical.choice`, and `Quot.sound`.

The enumeration command accepts `N D12 D13 D23` and returns all compatible `(a,b,c,d,e)` count vectors. For `3 2 2 2`, it returns `(0,1,1,1,0)` and `(1,0,0,0,2)`. Infeasible summaries return the empty set.

The independent script uses exact rational arithmetic. It checks all 53,130 count vectors through length 20, exact fibre intervals and cardinalities, actual rooted-state pruning for 2–8 states, normalized conditional distributions, and finite-sample information identities. It also checks 15,059 model-pair/length combinations through length 10, covering every pair of five-category supports and nonuniform examples. It additionally checks the direct algorithm on 3,024 arbitrary summaries, including infeasible inputs. These finite checks do not replace the arbitrary-length Lean proofs.

## Scope and review

For a symmetric state model with a uniform root, the five equality categories represent the state-label orbits. For other models, reducing labeled patterns to those five categories can itself discard additional information; the results here analyze the subsequent pairwise reduction. Model formulas, actual conditional distributions, probability and log-likelihood derivatives, full and marginal score identities, and nonnegative finite information loss are stated explicitly in the formalization. The sufficiency classification permits zero probabilities. The relative-entropy and Fisher formulas use positive models, where ordinary logarithms and scores are finite; extended relative entropy and boundary derivatives are outside their scope.

The Palomar metadata is self-assessed and records the AI-assisted provenance. No external author endorsement or human line-by-line review is claimed.
