# Maximum-likelihood topology search beyond Jukes–Cantor

The draft proposes a resolution of `linder2005.7` for common-mechanism likelihood. The reduction works for jointly fitted GTR and other subfamilies containing the short equal-rates witness, for the full general Markov model, and for every fixed positive stationary generator, with a uniform or nonuniform stationary distribution. Each extension allows a strict clock when the reference model permits the short ultrametric branch times. For a uniform or rational fixed stationary reference mass it gives a rational likelihood-threshold decision reduction.

Balanced constant columns control the determinant of each pair table. A competitive edge matrix is close to a permutation. After relabeling hidden vertices, all off-diagonal transition probabilities are small while the observable likelihood stays the same. The resulting likelihood sandwich transfers a binary parsimony gap to topology search. The hardness extends to sufficiently accurate additive and multiplicative approximation in the normalized excess loss.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Finite rational checks](checks/verify.py), [independent checks](checks/verify_independent.py), and [source review](RESEARCH.md)
- [Lean proofs](lean/LikelihoodPadding/Main.lean), [definitions](lean/LikelihoodPadding/Defs.lean), and [standalone Palomar source archive](submission.zip)

The synthetic checks use exact rational arithmetic. They compare edge and
leaf-pair determinants, check the hidden relabeling and compare explicit
clock-compatible weights with independently evaluated witnesses.

```sh
python -B checks/verify.py
python -B checks/verify_independent.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The extracted standalone archive places the Lean project at its root.
Run `python -B checks/package_submission.py` to rebuild it.

Lean verifies the finite analytic estimates and threshold comparison. The
rooted tree probability and short-time witness arguments, the source
parsimony gap, and the polynomial-time reduction are manuscript scope.
