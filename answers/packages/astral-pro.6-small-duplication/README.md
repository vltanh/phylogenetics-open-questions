# Consistency regimes for ASTRAL-Pro under DLCoal

[Question](../../../questions/astral-pro.6.json) · [Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Formal scope](LEAN.md)

For exact independent DLCoal families on a fixed species tree with positive internal quartet lengths, original ASTRAL-Pro with Algorithm 1 is consistent for $0\le\lambda<\log(1+g/n)/(L+H)$, with $g=\min_Q e^{-\mu L_Q}(1-e^{-d_Q})$. At each finite duplication rate, sufficiently low loss and fast coalescence give a complementary guarantee. Both regimes allow arbitrary ties among minimizing roots, sampling conditional on nonemptiness and the published Algorithm 2 candidate search.

These sufficient conditions depend on the species tree and the rates. With unequal population widths the original objective can fail outside them. The positive regimes permit arbitrary minimizing roots, including choices based on the full sample.

In the rate bound, $L$ is the total duration, $H$ the longest path from the origin, $L_Q$ the length of the union of the paths for quartet $Q$, and $d_Q$ its internal coalescent length. Restricting the ordinary coalescent to the surviving species gives the no-birth signal. The low-ILS calculation uses complete sorting, path gaps in a pure birth process and nested species clades.

The [counterexample for branch-dependent population sizes](https://github.com/vltanh/phylogenetics-open-questions/blob/ed1f314d6057a621f08d77d990d0f5dc648b4282/answers/packages/disco.1-small-duplication/docs/paper.pdf) concerns the general consistency question. The [rooting lemma](https://github.com/vltanh/phylogenetics-open-questions/blob/ed1f314d6057a621f08d77d990d0f5dc648b4282/answers/packages/astral-pro.2-small-loss-consistency/docs/paper.pdf) applies on loss-free, completely sorted families.

## Verification

Lean proves the single-copy class score, pointwise and expected margins, sufficient rate regions and finite-sample bounds for unrestricted and witness-retaining searches. On sorted histories it derives the common margin from historical representatives, speciation triples and invariance of admission. The continuous-time distribution, loss-free rooting lemma, historical interpretation, quartet encoding and Algorithm 2 retention are inputs justified in the manuscript.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

```sh
python3 checks/verify.py
python3 checks/low_ils.py
python3 checks/sorted.py
python3 checks/package_source.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
```

[Source archive](palomar-source.zip) · [Checksum](palomar-source.zip.sha256) · [Comparator configuration](lean/palomar/SmallDuplication/comparator.json)

## Credits

Chao Zhang, Celine Scornavacca, Erin K. Molloy and Siavash Mirarab posed the question. The-Anh Vu-Le directed the work. The tree definitions adapt the sibling GDL argument at commit `ebb4d6cd5e66b9a3b15ae9e78ff889cd0d2749df`.
