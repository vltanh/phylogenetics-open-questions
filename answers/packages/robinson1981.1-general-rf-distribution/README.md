# Exact RF distributions for the original general tree model

**Result status: Claimed.** Question `robinson1981.1` is answered by a proposed exact polynomial algorithm for the full Robinson–Foulds (1981) tree class: arbitrary degrees, taxa at internal vertices, and several distinct taxa on one vertex. The pinned Lean build and local Comparator passed all 13 split-space and dynamic-programming targets.

The central characterization is

\[
\mathcal G_X\cong\mathcal P_X\times\{0,1\}^{|X|},\qquad
G_T(z)=(1+z)^{|X|}P_{\widehat T}(z),\quad |X|\ge3.
\]

Here `P` includes **all resolutions** of ordinary leaf-labeled trees, and the cube records which trivial splits are present. The product is an isometry for RF distance. The distribution depends on the reference’s nontrivial splits. The free trivial-split coordinates contribute the same binomial factor. For two taxa the polynomial is `1 + z`. If the sphere count at distance one is `c₁` and the reference has `e` edges, `e` neighbours come from a single contraction and `c₁ − e` from a single decontraction.

## Prior work and the actual contribution

The nonbinary leaf-only counting subproblem was already answered by [Hendy, Little and Penny (1984)](https://doi.org/10.1137/0144075). [Steel (1988), Theorem 1](https://doi.org/10.1137/0401050) explicitly states the exact recurrence for both all-resolution and binary target spaces. The weighted evaluator here builds on that all-resolution recurrence.

The proposed extension makes the original model's free trivial splits explicit and gives a practical dynamic program for its all-resolution distribution. Its conservative bound is **O(n⁵) integer arithmetic operations, O(n³) stored integers**, with polynomial bit complexity. No fixed maximum degree, fixed number of taxa, or binary reference assumption is used. The source audit and the distinction from prior algorithms are in [NOVELTY.md](NOVELTY.md).

## Files

| Deliverable | Location |
|---|---|
| Paper with complete mathematical argument and cited background | [docs/paper.pdf](docs/paper.pdf), [docs/paper.tex](docs/paper.tex) |
| Exact solver, Python standard library only | [src/general_rf.py](src/general_rf.py) |
| Input with both multiple and internal taxon labels | [examples/internal_labels.json](examples/internal_labels.json) |
| Independent exhaustive checks and recorded results | [checks/verify.py](checks/verify.py), [checks/results.json](checks/results.json) |
| Canonical split model, product theorem, and DP proofs | [lean/GeneralRF](lean/GeneralRF) |
| Standalone Challenge, Solution, metadata, and Comparator config | [lean/palomar/GeneralRF](lean/palomar/GeneralRF) |
| Reproducible submission bundle | [submission/GeneralRF-submission.zip](submission/GeneralRF-submission.zip) |

## Run it

```sh
python3 src/general_rf.py examples/internal_labels.json --radius 2
python3 checks/verify.py
python3 submission/build.py
python3 checks/verify_package.py
```

For the five-taxon example, the exact sphere counts are

`[1, 9, 39, 107, 195, 231, 169, 69, 12]`.

They sum to **832** general trees; the uniform-null probability of distance at most two is **49/832**. The uniform null counts each label-preserving tree isomorphism class once. It is not the distribution obtained by sampling binary trees and contracting random edges.

## How it works

First complete the reference by adding every missing trivial split. Its internal vertices form a weighted tree, with vertex weight `degree − 2`. For a retained set of reference internal edges, each contracted component of weight `w` contributes the known refinement polynomial for `w + 2` leaves. A contracted edge has factor `z`; a retained edge has factor `1 − z²`.

The evaluator processes children and remembers only the weight of the component still connected to the current root. This groups the exponentially many edge choices into polynomially many table entries. Multiplication by `(1 + z)^n` then restores the original general model.

## Checks performed

- **320 three-way comparisons** between the dynamic program, an independently written exponential cut sum, and direct compatible-split distance histograms. Every reference through six taxa was covered, plus 53 seven-taxon references.
- Every general reference/target pair through five taxa, plus twelve references against all **15,104** six-taxon general trees.
- Explicit two-taxon exception, multiple/internal labels, arbitrary degrees, and exact total counts.
- An illustrative 80-taxon binary caterpillar completed in about **0.42 seconds**, returning 235 exact coefficients. Timings are environment-specific.
- Independent enumeration from literal graph operations matched all distance histograms through five taxa and twelve histograms on the 15,104 six-taxon tree classes.
- The exact solver passed the 80-taxon caterpillar with a Python recursion limit of 64 after the traversal changed to iterative postorder.
- Shared definitions and all 13 Challenge/Solution statement headers match. Local Comparator replayed all 13 Solution proofs through the default Lean kernel. Axiom inspection found only `propext`, `Classical.choice`, and `Quot.sound`.

## Formalization boundary

The Lean targets prove the canonical compatible-split product decomposition, its distance polynomial factor, the equality of the polynomial DP with an independently enumerated cut specification, and finite state/degree bounds. The Challenge imports only Mathlib, and its definitions match the library verbatim.

The manuscript supplies the graph-to-split characterization, classical leaf-insertion enumeration, and Hendy–Little–Penny interpretation of the cut sum. It also establishes operational running time and bit complexity using the Lean table bounds. Independent exact tests check the Python solver. Local Comparator used a temporary configuration with NanoDa disabled because it was unavailable. [Submission instructions](submission/README.md)
