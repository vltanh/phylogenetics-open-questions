# Almost all binary phylogenetic networks are determined by two leaf cards

Choose a binary network uniformly up to leaf-preserving isomorphism at fixed leaf set and reticulation number $r$. With at least three leaves, the probability of leaf-reconstruction number at most two tends to one as $r+|X|$ grows. For fixed $X$ and growing $r$, the probability that every pair determines the network and no single card does tends to one.

The binary result uses the uniform law on leaf-preserving classes in each nonempty stratum, with at least three leaves. It covers arbitrary mixtures of these laws escaping bounded size. Decomposable networks with at least five leaves use van Iersel and Moulton, Corollary 6.3. The manuscript makes no assertion for a uniform draw from an infinite set or for general nonbinary hosts.

[Paper](docs/paper.pdf) and [LaTeX](docs/paper.tex) give the argument for [the catalogue question](../../../questions/vaniersel2018-leafreconstructibility.7.json). The [counting note](docs/asymptotic-research-note.md) explains the probability model and the [references](docs/literature.md) identify the external theorems.

## Verification

Lean proves rigid-core reconstruction, pairing and orbit identities, the internal relabelling action, distinct placement counts and limiting frequency statements for finite graph representatives. The fixed-leaf limit requires the base placements and asymptotically matching counts. Given the bounds on exceptional counts, total counts and generator ratios, the joint limit proves that the fraction of representatives satisfying a chosen predicate or having a determining pair tends to one. The application takes that predicate to be decomposability. Blob membership, validity of the single-card alternatives as networks, list and cherry counts, random graph inputs and the bounded-reticulation case use the manuscript arguments.

See [proof scope](docs/source-review.md), [declaration map](lean/palomar/RigidCoreTwoCards/formalization.yaml) and [local comparison](SUBMISSION.md). For the finite diagnostics and build, run

```sh
python3 checks/verify.py
python3 progress/defect_probability.py
python3 checks/build_submission.py --check
cd lean
python3 scripts/check_package.py
lake build
lake env lean scripts/Audit.lean
lake comparator palomar/RigidCoreTwoCards/comparator.json
```
