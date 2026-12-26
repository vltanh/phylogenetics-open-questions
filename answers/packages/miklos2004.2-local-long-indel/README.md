# Local long-indel alignment

Draft resolution of `miklos2004.2`. This package uses the four published chop-zone tables to infer unknown core intervals within two otherwise independent background sequences. It reports exact local likelihoods, match and cut probabilities, and a best local matching. The input tables can be supplied with bounds to certify posterior error.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Python reference](checks/local.py) and [exact checks](checks/verify.py)
- [Lean proofs](lean/LocalIndel/Results.lean), [Comparator](lean/palomar/LocalIndel/comparator.json) and [standalone package](submission/palomar-submission.tar.gz)

Run `PYTHONDONTWRITEBYTECODE=1 python3 checks/verify.py` from this directory. The reference code uses Python 3.10 or newer and the standard library. Supply dictionaries indexed by unmatched ancestral and descendant counts in leading, internal, trailing and no-match order. The match matrix uses ratios of substitution probability to stationary destination probability at positive residue coordinates. Supply prefix and suffix length probabilities for each word in increasing length order starting at zero. Use `Fraction`, integers or rational strings for exact weights. `align_local` returns likelihoods divided by the independent letter mass and the posterior grids. `best_local` returns the best cuts and matched coordinates. Set `require_match` to restrict both functions to alignments containing a match. Zero likelihood gives zero posterior grids and no maximum traceback.

From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. Lean verifies causal stabilization, the forward and reverse fixed-point equations, the endpoint partition, splitting at a marked match, the no-match ending mass and the likelihood and posterior bounds. The manuscript proves the full route-sum and marginal identities, the maximizing traceback and the arithmetic work bound.

Miklós, Lunter and Holmes supplied the model and question. The-Anh Vu-Le directed the research.
