# A two-rate breakpoint model for random signed inversions

The uniform stationary two-rate successor model has quadratic short-branch error. The best uniform equal-input fit has linear error. Their pair errors have a unique positive crossover. The signed quartet contrast distinguishes the true split under a stated short-tree condition. Tagged positions give exact finite-state pruning for fixed and stationary root words.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Finite-state reference](checks/semigroup.py), [exact checker](checks/verify.py), and [source and coupling checks](checks/review.py)
- [Lean proofs](lean/SignedInversions/Main.lean) and [proof correspondence](docs/CREDITS.md)
- [Standalone Lean source](palomar-source.zip) and [checksum](palomar-source.zip.sha256)

Run from this package directory.

```sh
python3 -B checks/semigroup.py --genome-size 4 --time 1 4 8 9 12
python3 -B checks/verify.py
python3 -B checks/review.py
```

Time is the expected number of inversions. The reference uses rational Poisson truncation with error bounds. The registered Lean proofs cover finite inversions and rate calibration, the exact row errors and crossover under the spectral moment assumptions, and the quartet moment and error inequalities. The derivation of the full spectral representation, continuous-time tree projection and tree-law coupling are manuscript proofs.
