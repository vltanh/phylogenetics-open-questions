# Integral flows and exact block interfaces for the indel likelihood problem

Draft answer to [`chindelevitch2006.5`](../../../questions/chindelevitch2006.5.json).
For the fixed-alignment tree HMM of Diallo, Makarenkov and Blanchette, a
signature-based transition graph retains each positive history and its exact
weight. A flow ILP on the graph has an integral relaxation. Rank-one cuts
certify independent likelihood-block optimization and posterior factorization.

The prototype compares literal emission rules and checks bridge weights
against direct graphs. Independent enumeration verifies exact path
products and scaled unit flows on finite synthetic inputs. The alignment,
tree and parameters are fixed, and the number of emitted states can still
grow exponentially in the number of leaves.

- [Draft PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](docs/SOURCES.md) and [credits](docs/CREDITS.md)
- [Pinned Lean and standalone Palomar archive](SUBMISSION.md)

```sh
python -B checks/verify.py
python -B checks/verify_independent.py
```
