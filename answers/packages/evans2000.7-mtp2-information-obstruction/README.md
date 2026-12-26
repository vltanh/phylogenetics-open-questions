# Positive dependence does not force information subadditivity

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

Partial result for [evans2000.7](../../../questions/evans2000.7.json).

Evans, Kenyon, Peres and Schulman ask which assumptions imply that the information in a set of observations is at most the sum of the individual informations about the target. Even strictly positive MTP2 laws with uniform binary marginals, exchangeability and bit-flip symmetry can violate that inequality by an arbitrarily large factor. The separate question about ferromagnetic Ising models on graphs remains open here.

## Results

For `m ≥ 1`, give the two constant `(m+1)`-bit words weight 2 and every other
word weight 1, then normalize by `2^(m+1)+2`. Set `D = 2^m+1` and
`C = log(32/27)`. The first bit is `X` and the remaining bits are the observations.

- The law is normalized, strictly positive, MTP2, exchangeable, and bit-flip
  symmetric.
- Its joint information is exactly `C/D`.
- Each individual information is exactly
  `F(1/D)`, where `F(t) = ((1+t)/2)log(1+t)+((1−t)/2)log(1−t)`.
- The joint information divided by the sum of individual informations is at
  least `5D/(32m)`. No constant independent of dimension can repair the proposed
  inequality for this class.
- At `m=3`, the gap is
  `(51 log 3 − 46 log 2 − 15 log 5)/9 > 0`, certified by the exact integer
  inequality `3^51 > 2^46·5^15`.

The total joint information in this family tends to zero. An unbounded ratio is compatible with vanishing reconstruction advantage.

## Files and formal scope

| File | Purpose |
|---|---|
| [docs/paper.pdf](docs/paper.pdf) | Complete mathematical draft and limitations |
| [docs/paper.tex](docs/paper.tex) | Reproducible manuscript source |
| [lean/MTP2Information/Defs.lean](lean/MTP2Information/Defs.lean) | Explicit finite law, all coordinate marginals, Shannon information |
| [lean/MTP2Information/Law.lean](lean/MTP2Information/Law.lean) | Normalization, positivity, MTP2, symmetries, split-coordinate identification |
| [lean/MTP2Information/Information.lean](lean/MTP2Information/Information.lean) | Marginal summation, information identities, logarithmic bounds |
| [lean/MTP2Information/Main.lean](lean/MTP2Information/Main.lean) | Integer certificate, four-bit violation, unbounded amplification |
| [lean/palomar/MTP2Information](lean/palomar/MTP2Information) | Independent Challenge, Solution, Comparator configuration, v0.4 metadata |
| [checks/verify.py](checks/verify.py) | Exact rational finite checks and high-precision formula cross-checks |
| [audit/literature.md](audit/literature.md) | Prior-work search, distinctions, and novelty limits |
| [audit/question.json](audit/question.json) | Original catalogue entry |

For the positive exchangeable binary law, jointInfo m measures information between the distinguished bit and the remaining m bits. With m = n+1, allSinglesInfo n sums the actual coordinate informations. Lean proves the four-bit violation and a witness exceeding any prescribed integer multiplier.

See [verification](VERIFICATION.md) for the proof outline. The FKG interpretation is a cited consequence of the lattice inequality.

## Reproduce

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/validate_package.py
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
cd ../lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/MTP2Information/comparator.json
```
