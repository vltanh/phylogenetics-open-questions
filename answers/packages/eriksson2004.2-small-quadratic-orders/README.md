# Quadratic Gröbner bases at seven vertices and a counterexample at nineteen

[Paper (PDF)](docs/paper.pdf) · [TeX](docs/paper.tex) · [Standalone Palomar source](submission/source.tar.gz)

This draft gives explicit term orders and reduced bases of degree at most two for both seven-vertex cases of `eriksson2004.2`. The balanced and caterpillar models have 96 and 92 linear binomials, respectively, identifying assignments with equal transition columns. Their remaining 345 and 469 basis elements are quadrics. A 19-vertex binary tree refutes the all-sizes conjecture. Its toric ideal requires a cubic generator under every term order.

Eriksson's Equation (1) uses a uniform root and four independent transition entries shared by all edges. Section 2, p. 150 reports quadratic generation for these two tree models in Table 1 and describes a search that found no quadratic Gröbner basis for either. The known quadratic generators leave the term-order question open. Hara and Takemura's Theorem 1 covers chains, which have internal outdegree one. The group-based models studied by Sturmfels and Sullivant allow different edge parameters and use leaf marginals. The present certificates address the fully observed homogeneous tree models. [Eriksson (2004)](https://doi.org/10.1145/1005285.1005308) · [Hara and Takemura (2011)](https://doi.org/10.14490/jjss.41.033) · [Sturmfels and Sullivant (2005)](https://doi.org/10.1089/cmb.2005.12.204)

## Replay

From the package root, compile the arithmetic verifier into a scratch directory on disk.

```sh
mkdir -p "$HOME/.local/state/agent-scratch/seven-node-orders"
c++ -std=c++17 -O3 -Wall -Wextra -pedantic checks/verify.cpp \
  -o "$HOME/.local/state/agent-scratch/seven-node-orders/verify"
"$HOME/.local/state/agent-scratch/seven-node-orders/verify" checks/certificates.txt
```

The verifier enumerates both complete sets of 128 state assignments and verifies the weight lists by testing 263,760 and 301,122 disjoint pairs of supports using exact integer arithmetic. The cone argument in Theorem 1 makes the check apply in every degree.

The independent command `python checks/verify_obstruction.py` enumerates all $2^{19}$ labellings and recovers the two-point cubic fiber. [Companion derivation](https://github.com/vltanh/phylogenetics-open-questions/blob/f1f2e689e1093feee14f50ec8c79ead0a8e793f3/answers/packages/eriksson2004.1-regular-cubic-obstruction/docs/paper.pdf)

## Lean draft

`SevenNode/Model.lean` states the original transition-count map, the precise term order and the binomials. `SevenNode/Proof.lean` leaves five proofs unfinished. They cover the column table, the finite certificate the algebraic proof that the binomials are reduced bases, the 19-vertex fiber, and its degree obstruction. The Palomar challenge and solution expose the displayed theorems. Lean 4 is pinned to `v4.37.0-rc1` and Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Compilation and Comparator replay are deferred.

Nicholas Eriksson formulated the question and supplied the original model and calculations. The-Anh Vu-Le directed the new draft. OpenAI Codex assisted with source review, certificate discovery and verification, writing and Lean statement drafting.
