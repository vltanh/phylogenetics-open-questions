# Sampling level-one networks with a prescribed binet count

Moulton, Oldman and Wu ask how to sample rooted, binary, leaf-labelled level-one networks from a given distribution, including uniformly. Their network class includes trees and triangles and has a branching root. Stufler's Proposition 2.2 gives the **published uniform solution** for this class. The new **claimed extension** samples uniformly given both the number of reticulations and the number of two-leaf restrictions that are reticulate. It also samples any rational mixture of the feasible joint strata. [Original question, §6](https://doi.org/10.1016/j.ipl.2017.03.002) · [Stufler's sampler](https://doi.org/10.1002/rsa.21065)

[Draft PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source and statement comparison](docs/sources.md) · [Implementation](sampler.py) · [Standalone Palomar source](lean/palomar/GallSampler)

Each sample is a JSON object with root, arcs and the vertex-to-taxon map. The first command samples a uniform network on 50 labelled leaves. The second conditions an eight-taxon draw on one reticulation and seven reticulate pairs. The system random source is the default. Add `--seed` to replay a draw.

```sh
python3 sampler.py 50
python3 sampler.py 8 --stratum 1 7 --seed 319
python3 checks/verify.py
```

In Python, `Sampler(8).sample(masses={(0,0):1, (1,7):2})` assigns probability 1/3 to the tree stratum and 2/3 to the second stratum, with each network equiprobable within its stratum. Call `graph` on the returned branching description for the arc list. A mass proportional to a stratum count times a per-network weight gives the corresponding tilted network distribution. Empty strata are rejected. Large unrestricted samples use the scalar table. Joint conditioning stores up to a polynomial number of coefficient cells and can cost substantially more.

## Checks and provenance

Pair restriction and graph generation were implemented independently of the coefficient recurrence. Joint counts agreed on all 1, 3, 36 and 723 labelled graphs of orders one through four. Sampling and decoding exercised all 425 nonempty strata through nine taxa and the unconditioned 50-leaf case. The tests include a prescribed two-cell mixture and invalid support. The PDF was compiled with pdfLaTeX, and the Palomar source, declared targets and metadata were statically checked.

Five library proofs in `lean/GallSampler/Results.lean` remain unfinished. The Challenge repeats their statements with intentional placeholders. Lean compilation, Comparator and kernel checking are deferred. The probability proof covers fair-bit sampling; the deterministic seed provides reproducibility. Independent mathematical and formal-fidelity review remain outstanding.

The Formal Phylogenetics project supplied the catalogue and research direction. OpenAI Codex derived the pair-statistic recurrence, prepared the manuscript and implementation, wrote the uncompiled Lean sources and ran the listed checks. Stufler's uniform construction and Bouvel, Gambette and Mansouri's structural specification are credited separately.
