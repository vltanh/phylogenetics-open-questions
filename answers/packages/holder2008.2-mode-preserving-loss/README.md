# Losses preserving posterior tree modes

Holder, Sukumaran and Lewis (2008) ask which tree losses guarantee that a posterior mode minimizes expected loss. The published identical-category answer is the scaled zero-one loss, up to outcome-dependent offsets and the degenerate constant-action case. Lambert and Shoham give the corresponding payoff characterization in Proposition 7.2 and Gneiting treats the classification loss in pp. 204–206. The manuscript characterizes all extra reports when the truth and action spaces differ, including reporting an unresolved topology for binary truths. [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Holder et al.](https://doi.org/10.1080/10635150802422308) · [Lambert and Shoham](https://ai.stanford.edu/~nlambert/papers/Lambert_Shoham_%28EC_2009%29.pdf) · [Gneiting](https://doi.org/10.1002/sta4.148)

If the ordinary errors all cost c after subtraction of the diagonal loss, each extra report has a total positive discount budget of at most c. Uniformly distributing a report's credit over its binary refinements yields an explicit mode-preserving loss. For the capped RF dissimilarity proposed by Huggins et al., the sharp universal raw cap is 3/2 for binary truths and arbitrary reports, 1 for arbitrary truths and reports, and 2 for binary truths and reports with at least five taxa. The four-taxon binary-only space is equidistant. Choosing the loss most appropriate for a particular scientific application remains a preference judgment. [Local RF question](https://doi.org/10.1093/sysbio/syr021) · [Capped-RF complexity](https://github.com/vltanh/phylogenetics-open-questions/pull/687)

## Computation

Run `python mode_loss.py input.json` for a rational loss matrix. JSON fields are `loss` (reports by truths, ordinary reports first), `mode` (zero-based index) and `margin` (in [0,1]). An example is `{"loss":[[0,1],[1,0],[0.2,0.3]],"mode":0,"margin":"1/4"}`. The output gives the universal guarantee, largest regret at that margin, competing report and a posterior attaining it. [Implementation](mode_loss.py)

## Proof scope

Lean proves that the loss-matrix budget suffices for every posterior mode to be a Bayes action. It also proves that, for positive ordinary error cost, the budget on an extra report is equivalent to pointwise domination by a randomized ordinary report. The manuscript proves necessity, the capped Robinson–Foulds thresholds and the extremal posterior formula. [Lean proofs](lean/ModeLoss/Results.lean) · [Manuscript](docs/paper.pdf)

Run `python -B checks/verify.py` for exact rational risk comparisons and exhaustive small-tree checks. From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. The Challenge, Solution and Comparator are in [the Palomar source directory](lean/palomar/ModeLoss/).
