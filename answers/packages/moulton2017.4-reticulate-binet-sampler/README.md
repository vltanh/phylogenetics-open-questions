# Sampling level-one networks with a prescribed binet count

Moulton, Oldman and Wu ask how to sample rooted, binary, leaf-labelled level-one networks from a given distribution, including uniformly. Their network class includes trees and triangles and has a branching root. Stufler's Proposition 2.2 gives a uniform sampler for this class. The conditioned sampler draws uniformly given the number of reticulations and the number of reticulate two-leaf restrictions. It also samples any rational mixture of the feasible joint strata. [Original question, §6](https://doi.org/10.1016/j.ipl.2017.03.002) · [Stufler's sampler](https://doi.org/10.1002/rsa.21065)

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source and statement comparison](docs/sources.md) · [Implementation](sampler.py) · [Comparator source](lean/palomar/GallSampler)

Each sample is a JSON object with root, arcs and the vertex-to-taxon map. The first command samples a uniform network on 50 labelled leaves. The second conditions an eight-taxon draw on one reticulation and seven reticulate pairs. The system random source is the default. Add `--seed` to replay a draw.

```sh
python3 sampler.py 50
python3 sampler.py 8 --stratum 1 7 --seed 319
python3 checks/verify.py
```

In Python, `Sampler(8).sample(masses={(0,0):1, (1,7):2})` assigns probability 1/3 to the tree stratum and 2/3 to the second stratum, with each network equiprobable within its stratum. Call `graph` on the returned branching description for the arc list. A mass proportional to a stratum count times a per-network weight gives the corresponding tilted network distribution. Empty strata are rejected. Large unrestricted samples use the scalar table. Joint conditioning stores up to a polynomial number of coefficient cells and can cost substantially more.

## Proof scope

The checks compare the integer recurrence to joint counts from independent graph generation and test whether decoded samples have the requested statistics. They exercise unconditional sampling, a rational mixture and invalid support. The manuscript proves the graph decomposition, coefficient recurrence and polynomial bit-cost bound.

Lean verifies uniformity under constant presentation multiplicity, the production-trace probability, and the mass of a stratum given its positive count. From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`. [Proofs](lean/GallSampler/Results.lean)
