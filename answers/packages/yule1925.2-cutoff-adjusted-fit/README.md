# yule1925.2 — finite-age genus sizes after a catastrophe

**Mathematical status: Claimed.** Nine supporting Lean theorems pass kernel and axiom checks.

Exact answer to Yule (1925), Section IV, pp. 59–60: independent species extinction takes the original finite-age Yule family to a reweighted geometric mixture. It is not exactly another member except in the trivial cases. If q is species survival, a is the age cutoff and rho is the shape, put b=a/(a+q(1-a)), d(t)=1-(1-q)t, W(t)=(q/d(t))^rho and m=d(b)W(b). The extant-genus distribution has unnormalized mixing atom b^rho m and density rho*t^(rho-1)*W(t). Fitting the original family with cutoff b and the same shape gives TV error at most (1-sqrt(m))/(1+sqrt(m)). At finite positive age the unique match to both leading tail constants has shape log(b^rho*m/S)/log(b), where S is the survivor mass. No global best fit under an unspecified objective is claimed.

## Contents
- docs/paper.tex: self-contained manuscript and mathematical proofs
- research/AUDIT.md: source and repository audit
- research/source-question.tsv: exact catalogue row
- lean/YuleFit/Main.lean: matching analytic/algebraic lemmas
- lean/palomar/YuleFit: independently stated Challenge, Solution, comparator and metadata
- checks/verify.py: exact-rational regression checks

## Verification and scope
The integration replay passed all 8,960 exact rational assertions in `python3 checks/verify.py`. Run `lake update`, `lake exe cache get`, and `lake build` from `lean/` to reproduce the pinned build. The nine Solution theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`. The separate Challenge contains the intended theorem placeholders. Comparator and NanoDa replay remain pending.

The manuscript proves conditioning, mixture identifiability, change of variables, and the tail limit. It has received an integration review and remains pending peer review.
