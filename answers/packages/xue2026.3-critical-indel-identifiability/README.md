# Joint identifiability with equal insertion and deletion rates

Question `xue2026.3` asks whether Xue, Legried and Fan’s theorem extends to equal positive rates in their binary word process without immigration. The [manuscript](docs/paper.pdf) corrects the appendix second-moment equation, recovers the rooted metric from length variances and covariances, recovers the substitution rate from two centered-count moments, and reconstructs the root word from first-symbol probabilities at the first `M` leaf lengths. Known deterministic refresh distributions have one exception. When the root has only the refresh symbol, the substitution rate has no effect on the joint law. [Source audit](docs/RESEARCH.md)

The dependency-free Python reference inverts the finite probability coefficients using exact rational arithmetic. Run `python -B checks/verify.py` for 1,512 synthetic word inversions and separate moment checks. The tests use abstract binary words and synthetic distributions. [Reference implementation](src/finite_inverse.py)

The standalone archive includes TeX/PDF and a pinned Lean and Palomar project. Four proofs remain unfinished. Lean, Comparator and NanoDa execution were deferred. [Standalone archive](SUBMISSION.md)
