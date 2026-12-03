# Combining pair-HMM posteriors to decode a focal state path

Ariel Schwartz's §2.4.2, p. 17, asks how to combine the pair-HMM adjacent-state posterior tables for one sequence and decode its state path without multiple alignment. This draft gives exact Bayesian fusion when the informants are conditionally independent given the same focal path and their models share a known focal prior. The implementation tests whether each focal law is first-order Markov, which certifies when adjacent tables suffice for the fast fusion method. It uses the full pair-model transfers when they cannot be certified.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source scope and earlier work](SOURCE_AUDIT.md)
- [Exact reference decoder](checks/focal_fusion.py), [synthetic examples](checks/synthetic.py) and [checks](checks/verify.py)
- [Draft Lean statements](lean/FocalFusion/Main.lean), [pinned dependencies](lean/lake-manifest.json) and [Palomar metadata](lean/palomar/FocalFusion/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Run the standard-library Python examples and checks.

```sh
python checks/synthetic.py
python checks/verify.py
```

Use `collapse` to construct a weighted focal chain from a topologically ordered conditioned pair lattice, with a common integer label for every focal emission and `None` on partner-only arcs. Call `fuse_exact` with these chains and a common normalized `MarkovLaw` prior. The return value includes the fused chain and whether the Markov branch was certified. Its `marginals` method gives the exact focal state and adjacent transition tables. `best_supported` computes the best state or transition decision among words with positive fused posterior. `markov_map` applies on the certified branch, and `marginal_map` searches for exact marginal MAP in the general chain using prefix masses as bounds.

The examples use synthetic symbols and rational weights. Two informants with identical adjacent tables can yield different exact MAP, state and transition decisions, including under conditional independence. In the concrete semi-silent example, Markov completion assigns mass `1/6` to a focal word incompatible with the observed partner. The checks also cover a common nonuniform prior with structural zeros. The tensor branch and general marginal MAP can be expensive. Biological calibration and modeling correlated informants remain open.

The Lean draft captures the prior correction, adjacent consistency, span check, tensor identity, discrete decisions and the strict witness. Nine proof bodies remain unfinished. Lean and Comparator compilation were deferred. The-Anh Vu-Le directed the work. OpenAI Codex developed the source-specific formulation, manuscript, proofs, code, checks and draft Lean.
