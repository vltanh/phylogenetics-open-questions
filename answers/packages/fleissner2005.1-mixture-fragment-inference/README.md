# Fragment mixtures and rate heterogeneity for variable-fragmentation tree inference

The tree model redraws fragment boundaries at branch entrances conditional on residue length. It combines geometric fragment mixtures with inherited site rates or a reversible covarion kernel. Pair scores integrate boundaries, classes and unmatched-column orders. The joint tree score glues pair laws through stationary ancestral lengths and prunes characters on the homology subtrees. Finite enumeration supplies an unaligned likelihood and posterior bracket.

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex) and [reference implementation](checks/mixture.py)
- [Lean proofs](lean/FragmentMixture/Results.lean), [Comparator](lean/palomar/FragmentMixture/comparator.json) and [formalization metadata](lean/palomar/FragmentMixture/formalization.yaml)
- [Standalone Palomar archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Use `python3 checks/verify.py` and `python3 checks/independent.py` from the package root. Supply rational TKF branch parameters satisfying the stationary balance relation and a common fragment length law for all edges. The finite tree reference accepts parent-first edges, fixed observed lengths and row-stochastic character kernels. From `lean/`, run `lake build` and `lake env lean scripts/Audit.lean`.

Lean covers the geometric law, renewal and arrival formulas, marginal reversal under a weight-preserving history reversal, the orientation formula for shared tree lengths, and the finite probability and posterior cap bounds. The manuscript covers the continuous-time branch construction, homology assembly and reference inference.

Roland Fleißner, Dirk Metzler and Arndt von Haeseler posed the question. Fleißner developed the pair fragment-mixture HMM. Annabel Large and Ian Holmes gave a pair model with both types of mixture. The-Anh Vu-Le directed the work. OpenAI Codex contributed the proofs and reference checks.
