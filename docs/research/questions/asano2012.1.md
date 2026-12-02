# Compute hardwired RF directly for bounded total reticulation

`asano2012.1` · Section 7 (Final remarks), first open problem, p. 89. [Original paper](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-geometry/asano2012/paper.pdf#page=13) · [Archived source formulation](https://github.com/formal-phylogenetics/lean4-phylo-library/blob/1902133f51dd36a553df644cf03a1f2bbc1b747b/papers/lean4-phylo-geometry/asano2012/questions.toml#L4)

Is there a faster and more direct method to compute the Robinson–Foulds distance $d_{\mathrm{RF}}(N_1, N_2)$ between two phylogenetic networks without first constructing their cluster collections $C(N_1)$ and $C(N_2)$?

A draft on GitHub computes the hardwired multiset Robinson–Foulds distance directly in linear time for each fixed bound on the total number of reticulation vertices. It uses spanning-tree subtree summaries and allows arbitrary reticulation indegrees. Improving the packed worst-case bound on unrestricted networks remains open.

## Results and evidence

- **Direct hardwired RF comparison with bounded total reticulation** (partial answer). Direct linear-time for each fixed bound on the total number of reticulations, with arbitrary indegree. The time bound does not improve the general packed worst-case bound on all networks. [Answer](../../../answers/answer--asano2012.1-direct-reticulation.json) · [Scope record](../../../relationships/asano2012.1--answer--asano2012.1-direct-reticulation.json)

Proofs and source comparisons are in [asano2012.2-deterministic-runs/README.md](../../../answers/packages/asano2012.2-deterministic-runs/README.md), [asano2012.2-deterministic-runs/direct.md](../../../answers/packages/asano2012.2-deterministic-runs/direct.md).

## Executable checks

- [answers/packages/asano2012.2-deterministic-runs/check.py](../../../answers/packages/asano2012.2-deterministic-runs/check.py) returned success. 150634 cross-order signatures, 1500 network pairs passed

Source-page evidence for this comparison: normalized full quotation found. Physical PDF page(s): 13.
