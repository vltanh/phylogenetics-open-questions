# Finite-alphabet word and generator identifiability

Question `xue2026.2` asks for the finite-alphabet extension of Xue, Legried and Fan's joint identifiability theorem. The [manuscript](docs/paper.pdf) gives the extension under equal-input substitution on any finite alphabet. Under a general reversible generator, a fixed root word containing all symbols also determines the unknown stationary distribution and scaled generator. The method recovers position rows using finite first-symbol and length probabilities, then labels the rows by a unique product assignment. [Source audit](docs/RESEARCH.md)

The dependency-free Python reference solves the finite polynomial inverse, labels small alphabets by exact product comparisons, and recovers the transition matrix and stationary distribution. Run `python -B checks/verify.py` for 1,470 equal-input and 60 reversible exact synthetic recoveries. [Reference implementation](src/finite_rows.py)

The standalone archive includes TeX/PDF, Lean statements, and pinned Palomar sources. Four Lean proofs remain unfinished. Lean, Comparator and NanoDa execution were deferred. [Standalone archive](SUBMISSION.md)
