# Copy-count distances under duplication and loss

This is a draft answer to [disco.3](../../../questions/disco.3.json), posed by James
Willson, Mrinmoy Saha Roddur, Baqiao Liu, Paul Zaharias, and Tandy Warnow on
p. 627 of their DISCO article. OpenAI Codex developed the work and the draft
formalization under vltanh's direction.

The paper proves consistency of a normalized copy-count distance under the
stated branching model, with all-zero family ascertainment and some unknown
rate mixtures. It proves additivity for pairwise unfiltered ASTRID distances
under pure loss. The four-species filter of the published ASTRID-DISCO study
makes the limiting distance matrix nonadditive in a five-taxon example. In a
six-taxon example it also gives a worse BME score to the true topology than to
one NNI neighbor. Strict failures persist when edge-specific duplication and
loss rates are positive. The draft also gives a positive regime near zero
rates for GreedyBME with BME SPR.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact finite checker](checks/verify.py), run with `python checks/verify.py`
- [Lean and Palomar source](lean/) and [standalone archive](disco-count-palomar.zip)

The finite checker enumerates every relevant survival set, evaluates the two
matrices with rational arithmetic, and checks unfiltered additivity on the
same fixtures. It does not test the stochastic proofs. Lean and Comparator
compilation were deferred. The draft stages the conditional moment identities
of the count model, the positive half-edge calculation, and the two exact
counterexamples. The [Lean README](lean/README.md) lists open formalization
work. The homogeneous model away from the low-rate regime and the
general behavior of the other proposed internode matrices remain open here.
