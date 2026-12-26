# When allele coarsening preserves boundary-mutation PoMo

**Catalog question: resolved in the literature. Separate coarsening result: Claimed.** Question [`schrempf2016.8`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), Direct sequence-based inference, Schrempf et al. (2016). The new result has a source-reviewed, uncompiled Lean draft; it is not the resolution of the original construction request.

The arbitrary-alphabet PoMo construction is already present in the literature: [Borges et al. 2019](https://doi.org/10.1534/genetics.119.302074) formulate `K` alleles, and [Borges et al. 2022](https://doi.org/10.1111/2041-210X.13980) use the same general construction. Taking `K = 20` amino acids or `K = 61` standard-code sense codons and supplying a reversible mutation matrix gives the requested alphabet extensions. These are instances of an existing construction, not new results here.

There is also documented generic software: the [official RevBayes tutorial](https://revbayes.github.io/tutorials/pomos/) describes `fnPoMoKN` for any number of alleles, reversible mutation, selection, and phylogenetic likelihood. The tutorial specifies the **development branch `dev_PoMo_SNP`**. We inspected its arbitrary-`K` generator and reversible stationary-distribution code at commit `6a4f9f75c2625d19ff0b659d96568455814062f6`; we did not compile or benchmark that software or verify a stable-release amino-acid/codon workflow. Specialized codon selection and biological validation are further modelling tasks, not evidence that the general-alphabet theoretical construction remains open.

This directory credits that literature resolution and develops a distinct extension: **an exact characterization of when merging alleles preserves a boundary-mutation PoMo in ordinary time**.

## Result

For every virtual population size `N ≥ 2`, on the state space containing only supported mutation edges, the natural allele coarsening is strongly lumpable exactly when:

1. Every allele in a coarse class has the same total mutation rate into each other class.
2. Any coarse class containing a supported internal mutation edge has zero outgoing mutation rate.

When every coarse class has an exit, condition 2 becomes **no supported internal edge**. In particular, a connected codon model with a retained synonymous mutation cannot be reduced exactly to an amino-acid PoMo by summing synonymous allele counts.

This obstruction persists even if the underlying mutation chain is reversible and lumpable. The three-allele example groups `{0,1}` and `{2}`, with all off-diagonal rates equal to any `ε > 0`. The fixed population `N·0` and the hidden polymorphism `(N−1)·0 + 1·1` have the same coarse observation but outgoing rates `Nε` and `0`. Choosing `Nε < 0.1` keeps the example in the low-mutation regime.

## Files and verification

- [Manuscript PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean definitions](lean/PoMoCoarsening/Defs.lean), [main proof](lean/PoMoCoarsening/Main.lean), and [counterexample](lean/PoMoCoarsening/Example.lean).
- [Palomar Challenge](lean/palomar/PoMoCoarsening/Challenge.lean), [Solution](lean/palomar/PoMoCoarsening/Solution.lean), [comparator configuration](lean/palomar/PoMoCoarsening/comparator.json), and [registry metadata](lean/palomar/PoMoCoarsening/formalization.yaml).
- [Exact sparse generator and reduction test](checks/pomo.py); [independent checks](checks/verify.py).
- [Prior-work search and exclusions](SEARCH.md).

Lean/Mathlib `v4.37.0-rc1` built successfully. All 4 Solution targets passed the axiom audit with dependencies limited to `propext`, `Classical.choice`, and `Quot.sound`. Its definitions use the exact projected-generator formulation. The proof characterizes the boundary rows; it does not assume that they already agree. The common interior action may be any function of the observed population counts, so the main theorem applies to every neutral Moran PoMo. The expansion from the physical Moran generator into that projected action is explained in the paper and checked using full finite matrices; it is not separately formalized in Lean.

| Paper result | Lean declaration |
|---|---|
| Theorem 1: exact criterion | `PoMoCoarsening.lumpable_iff` |
| Corollary 2: open-block criterion | `PoMoCoarsening.open_blocks_iff` |
| Proposition 3: mutation-chain lumpability | `PoMoCoarsening.example_mutation_lumpable` |
| Proposition 3: PoMo obstruction for every `ε > 0`, `N ≥ 2` | `PoMoCoarsening.example_pomo_not_lumpable` |

No proof module or Solution contains `sorry`, `admit`, or added axioms. The four `sorry` terms in Challenge are intentional submission goals. The supplied source checker verifies copied definitions and exact Challenge/Solution signatures.

The exact arithmetic checks pass **4,065 generator/partition comparisons**, including every simple support graph on one through four alleles, every set partition, and `N = 2,3,4,5`, plus heterogeneous reversible rates. The checks compare full generator row sums with the criterion, rather than merely repeating the criterion. Counterexamples and valid bipartite reductions are also checked separately.

```sh
python3 checks/verify.py
python3 lean/scripts/check_package.py

# On a machine with the pinned Lean toolchain:
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PoMoCoarsening/comparator.json
```

The Palomar project path is `schrempf2016.8-pomo-alphabet-coarsening/lean`. The package is prepared for submission; no external submission was made. Lean/Mathlib are pinned to `v4.37.0-rc1`.

To rebuild the manuscript with a normal TeX installation:

```sh
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

## Scope and remaining work

The original theoretical construction request is resolved by prior publications and has a documented generic implementation. Our separate result supplies a sharp reduction criterion and a sparse generator/decision prototype. Production amino-acid/codon workflows, biological validation, selection-dependent coarsening, weak lumpability, and controlled approximation error remain outside this package's scope; this list does not reopen the catalog's construction question. Strong lumpability is tested on accessible supported-edge states; adding unreachable polymorphic states can change the answer.

The-Anh Vu-Le directed the work. OpenAI Codex prepared the mathematics, code and draft. The published verification record covers the Lean build and axiom audit. Apache-2.0, under the repository [license](../../../LICENSE).
