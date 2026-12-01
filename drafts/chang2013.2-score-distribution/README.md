# Exact duplication–loss score distributions

Question **`chang2013.2`** (Chang, Górecki and Eulenstein, 2013): chart the distribution of reconciliation costs over candidate species trees for a fixed dataset.

This draft gives a **complete finite joint histogram** of duplication and loss scores over all rooted binary species trees, for any fixed rooted binary gene forest. It allows repeated gene copies, missing species, arbitrary numbers of taxa and families, and singleton families. One directory contains the manuscript, implementation, Lean proofs, and Palomar files.

## Result

For species set `C`, compute a sparse polynomial `H_C(x,y)`. A root split `A | B` contributes its exact local duplication/loss monomial times `H_A H_B`. Choosing the side containing the smallest taxon first prevents duplicate counting. The coefficient of `x^d y^l` is the number of species trees with scores `(d,l)`.

The local decomposition is proved from **actual LCA addresses**, including duplications inside a single species and gene edges entering a subset from above. Gene families originate at the LCA of their observed root support, so no basal losses above that point are charged. Missing species within the unpruned host subtree can contribute losses; this is not the alternative host-pruning convention.

There are `2^n−1` subset states and `(3^n−2^(n+1)+1)/2` split transitions. Constructing the support-pair profile first costs `O(N)` operations for total input size `N`, including singleton families, with the ordinary bitmask word costs. After preprocessing, the full recurrence runtime includes histogram convolution. With `M` internal gene vertices, a conservative dense bound is `O(3^n (M+1)^4 (n+1)^2)` coefficient operations and `O(2^n (M+1)^2(n+1))` coefficient storage; coefficients have `O(n log n)` bits. This improves on explicit enumeration of `(2n−3)!!` species trees, while remaining exponential in `n`.

The implementation also exactly un-ranks every score class, enabling uniform conditional sampling, and reports the first and second moment sums.

## Reproduce

```sh
python3 checks/solve.py checks/example.json
python3 checks/verify.py
python3 checks/static_audit.py
python3 checks/package.py
```

`solve.py` reads nested JSON binary trees with species-name strings at leaves. Its `--sample D L --seed N` option samples a species tree uniformly from the selected nonempty score class. Integer rank selection avoids floating-point probability error.

The supplied six-species example has **945** candidate trees and **37** distinct score pairs. Its duplication sum is **4,905** and loss sum **19,800**. `checks/example_output.json` contains the full exact histogram.

## Verification status

- **Paper and Lean proofs.** the full LCA bridge, local nonnegativity, species-tree completeness, and inside recurrence are present, not hypotheses supplied to a convolution theorem.
- **Independent executable checks:** 91 gene forests, 16,995 directly scored species trees, and 16,050 exhaustive conditional unranking outputs pass. The checker uses leaf insertion and path LCAs rather than the DP's subset recurrence or local scoring formula.
- **Pinned verification.** Sandboxed Comparator accepted all 14 original
  targets with Lean and NanoDa. An enforcing dependency audit checked 286
  local declarations for the permitted standard axioms.

The Lean model uses canonical recursive species trees directly. A separate unordered-tree quotient, Newick parser, coefficient-dictionary implementation, resource semantics, and full unranking implementation are outside the formalized core. The paper identifies these boundaries. The Python checks do not replace the unrestricted proof.

## Contents

- `docs/paper.tex`, `docs/paper.pdf`: self-contained draft and proof-to-declaration table.
- `lean/ScoreDistribution/Defs.lean`: actual tree, LCA, gene-fork, score, and DP definitions.
- `lean/ScoreDistribution/Bridge.lean`: exact LCA-to-local-score proof.
- `lean/ScoreDistribution/Inside.lean`: complete species-tree enumeration and generating-function recurrence.
- `lean/palomar/ScoreDistribution/`: independent Challenge, Solution, Comparator configuration, v0.4 metadata.
- `checks/`: exact solver, independent verifier, static audit, reproducible package builder.
- `STATUS.md`: source audit, prior-art exclusions, remaining work.
- `SUBMISSION.md`: submission path and verification commands.

## Contribution and limits

This is a generating-function extension of established subset optimization, not a claim to invent root-split dynamic programming. Chang et al. already counted optimal and worst-case trees. Górecki et al. (2017) gave specialized mean formulas. The proposed contribution is the full joint finite histogram for arbitrary fixed multicopy forests, with exact local-score semantics and conditional enumeration.

The catalogue question remains **Partial**. The histogram uses the unpruned
host for each family. Chang et al. also treat deep-coalescence and
Robinson–Foulds costs, and §3.2 uses the minus method for missing taxa.
Those distributions and asymptotic laws remain outside this package.
[Chang et al.](https://doi.org/10.1142/S0219720013420055)

The-Anh Vu-Le directed the project; OpenAI ChatGPT agents wrote the research draft, implementation, and Lean source, with parallel agent source review. Apache-2.0.
