# Two observed spins and triangular blocks in the Ising information inequality

**Partial** for `evans2000.6`. For any two observed spins in any finite zero-field ferromagnetic Ising model, there is a sharp upper bound on the information they contain about a third spin. Write b and c for its correlations with the observations and φ for the binary symmetric channel information in nats. Then the joint information is at most φ(b) + φ(c) − φ(bc), attained by conditionally independent observations. Every convex score of the posterior absolute magnetization obeys the same comparison. [Draft paper](docs/paper.pdf) · [TeX](docs/paper.tex)

The same bound holds when the observed pair separates the focal vertex from the rest of the observations, which includes all observed sets on a cycle. Replacing triangle factors by independent hidden stars also proves subadditivity for arbitrary observed sets on graphs assembled by attaching bridges and triangles at single vertices. The arbitrary-graph, arbitrary-observation-set case remains open. [Original problem, §9](https://doi.org/10.1214/aoap/1019487349)

## Prior work

Evans, Kenyon, Peres and Schulman prove the tree inequality and a stronger channel-domination theorem on trees. Griffiths supplies the applicable correlation inequalities. The three-variable star criterion is related to the binary latent-tree model and to classical Ising star–triangle transformations. Abbe and Boix Adserà obtain pathwise results for spin synchronization and chi-squared information. Repository PR 424 treats an obstruction for a more general class of positive laws. [Griffiths](https://doi.org/10.1063/1.1705219) · [Latent tree constraints](https://doi.org/10.1214/11-EJS640) · [Star–triangle transformation](https://doi.org/10.1103/PhysRevLett.97.227205) · [Spin synchronization](https://arxiv.org/abs/1902.02431) · [PR 424](https://github.com/vltanh/phylogenetics-open-questions/pull/424)

## Verification

The Lean proofs compare the actual finite three-spin Shannon information, establish its extremal bound and equality case, and verify the conditional-channel and local-star identities. The paper applies these results using the standard Gibbs factorization, Griffiths's inequalities, the block-cut structure and the published tree information theorem. The axiom audit inspected 85 declarations. Independent numerical enumerations checked the pair bound on complete graphs, cycles and a triangle cactus, and all observed subsets on the last two classes. [Lean](lean/IsingPair) · [Enumeration](checks/verify.py)

```sh
python3 checks/verify.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/IsingPair/comparator.json
```

The Palomar project path is `lean`, the Comparator configuration is `lean/palomar/IsingPair/comparator.json`, and the metadata path is `lean/palomar/IsingPair/formalization.yaml`. [Metadata](lean/palomar/IsingPair/formalization.yaml) · [Credits](docs/CREDITS.md)
