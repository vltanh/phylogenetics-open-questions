# yule1925.2 — finite-age genus sizes after a catastrophe

**Mathematical status: Claimed. Formalization status: draft, uncompiled; not an end-to-end checked Palomar submission.**

Exact answer to Yule (1925), Section IV, pp. 59–60: independent species extinction takes the original finite-age Yule family to a reweighted geometric mixture. It is not exactly another member except in the trivial cases. If q is species survival, a is the age cutoff and rho is the shape, put b=a/(a+q(1-a)), d(t)=1-(1-q)t, W(t)=(q/d(t))^rho and m=d(b)W(b). The extant-genus distribution has unnormalized mixing atom b^rho m and density rho*t^(rho-1)*W(t). Fitting the original family with cutoff b and the same shape gives TV error at most (1-sqrt(m))/(1+sqrt(m)). At finite positive age the unique match to both leading tail constants has shape log(b^rho*m/S)/log(b), where S is the survivor mass. No global best fit under an unspecified objective is claimed.

## Contents
- docs/paper.tex: self-contained manuscript and mathematical proofs
- research/AUDIT.md: source and repository audit
- research/source-question.tsv: exact catalogue row
- lean/YuleFit/Main.lean: matching analytic/algebraic lemmas
- lean/palomar/YuleFit: independently stated Challenge, Solution, comparator and metadata
- checks/verify.py: exact-rational regression checks

## Verification and scope
Run python3 checks/verify.py. Lean 4 / Mathlib version is aligned to the reference directory. Run lake update and lake build Palomar in lean/ to check the draft, then use the indicated comparator. No compilation was performed in this session. The Challenge intentionally has holes; the Solution has no explicit admissions. Mathematical proofs of conditioning, mixture identifiability, change of variables and tail limit are in the manuscript; these semantic/measure-theoretic steps are not mechanized, so the Lean draft is not a full exact end-to-end match. The formal package is staged but still requires compilation, formalization of those steps and metadata/Comparator validation. No external Palomar submission or compiled paper PDF is claimed.
