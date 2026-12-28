# Exact Kimura tree and theta-trinet collision

Kriebel's explicit three-leaf comparison uses the edge vectors and four retained-parent terms in Equations (3), (6), (7), and (9). Arithmetic in the quadratic algebra with a generator that squares to 71 proves equality of the Fourier coordinates. Its real embedding gives equality of their inverse Fourier site-pattern values. [Preprint](https://doi.org/10.5281/zenodo.22136869) · [Lean definitions](lean/KimuraTrinet/Defs.lean)

Lean also establishes the stochastic row sums, strictly positive transition entries, strict eigenvalue bounds, the two inheritance bounds and the suppressed pendant product. The same explicit parameters satisfy K2P and K3P. The general derivation of the likelihood formulas and the blob and level classification appear in the manuscript. [Lean proofs](lean/KimuraTrinet/Main.lean) · [Manuscript 1.2.7](https://aleckriebel.com/research/exact-kimura-tree-network-collisions/Kriebel_2026_Exact_Tree_Theta_Trinet_Collisions_v1.2.7.pdf)

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/KimuraTrinet/comparator.json
```
