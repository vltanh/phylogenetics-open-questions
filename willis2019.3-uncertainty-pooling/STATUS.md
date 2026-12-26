# Result status: Partial

## Original target

**`willis2019.3`** proposes incorporating uncertainty in each estimated input tree into a confidence-set procedure through meta-analysis. Source: Willis, §7.2, published p.242, [DOI](https://doi.org/10.1080/01621459.2017.1395342). The exact catalogue row is preserved in `docs/question.json`.

## Established scope

For finite uncertainty laws on spiders with at least three pages, fixed normalized weights, and reported intrinsic study means and variances, the package gives the exact identified segment of pooled means, including three-atom extremizers and impossibility of a ray flip. It characterizes universal pooling information through folded scores and transfers an explicitly supplied calibrated score event to a confidence ball. Products allow varying page counts and dependent observed coordinates, using per-factor variances.

## Remaining gap

An identified set has no confidence level by itself. The package does not provide a sampling-model calibration or a general procedure on unrestricted BHV space. Only finite-support laws have the full Lean probability-to-moments bridge; the analytic extension to finite-second-moment laws is a checkpoint. The Lean drafts are source-reviewed and have not been compiled.

## Closure route and decision

Full closure requires a specified observation/estimation model, calibrated uncertainty propagation, and a confidence-set construction valid on the intended general tree space. Extending the current geometric special cases would not close that inferential gap. No full solution is claimed. This package is retained as **Partial**, and current research pivots to an untouched question with a plausible route to a complete answer.
