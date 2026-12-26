# Parsimony of the Hogeweg–Hesper group-average guide

**Claimed** for `hogeweg1984.2`. Their average-linkage option can converge to a tree that is suboptimal on its own generated alignment. On a quartet its unweighted parsimony length is at most four thirds of the optimum, even for multistate characters. The constant is sharp. On four times m leaves, at least 3^m − 2^m other binary trees can have strictly smaller scores. The constructions use ordinary match scores, positive gap charges and at most four sequence symbols. The result concerns the group-average option and leaves the observed ranks on the authors’ experimental sequences undetermined. [Draft paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original method](https://doi.org/10.1007/BF02257378)

Run `python3 checks/quartet.py` with four aligned row strings supplied as a JSON array on standard input. For example, `["AAA","ACC","CAA","CGG"]` forces the guide AC|BD, of cost six. AB|CD has cost five. For sequences subjected to the full progressive alignment workflow at smaller gap prices, the included `guard` function separates variable columns with a fresh invariant symbol. The paper proves that this retains the exact gapless alignment through ancestral comparisons.

Run `python3 -B checks/verify.py` to check 3,875 quartet profiles by independent Fitch scoring, 600 rational-weight profiles, exact progressive pair alignment and optional reweighting, and all designated competing trees for one to four groups. [Quartet calculation](checks/quartet.py) · [Checks](checks/verify.py)

## Lean formalization

The proofs cover the [quartet score identities and bounds](lean/GuideQuartet/Results.lean), [gapless alignment guard](lean/GuideQuartet/Alignment.lean), [average-linkage merge schedule](lean/GuideQuartet/OuterMerges.lean), and [distinct unrooted competitors](lean/GuideQuartet/Competitors.lean). The manuscript applies the guard to successive comparisons of ancestral state sets and uses the classical correctness of the Fitch recurrence.

Run `lake build` from `lean/` with the pinned toolchain. Lean, NanoDa, and verified Con-Ron accepted all 20 targets. The [source archive](submission.zip) contains the manuscript, proofs and executable examples. [Formalization metadata](lean/palomar/GuideQuartet/formalization.yaml)
