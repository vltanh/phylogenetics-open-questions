# Exact BHV geometric consensus on multipartite split-conflict components

**Question:** `billera2001.2` (2001). **Status:** **Partial** for the original broad question; claimed exact result for a recognizable arbitrary-size class. **Lean:** source-reviewed uncompiled draft, not kernel-verified.

Given a finite nonnegatively weighted sample of rooted phylogenetic trees on **any number of taxa**, form the observed-split conflict graph: vertices are all observed positive clades, and edges join incompatible clades. If **every connected component is complete multipartite**, with independent compatible pages `P_j` and all cross-page pairs incompatible, the **global** BHV Fréchet mean has the following explicit exact form in each component:

- Aggregate vectors `v_j = sum_i weight_i * x_{ij}`, where `x_{ij}` lists sample split lengths on page j (zeros if that sample is on another page).
- Normed total of competing observations `b_j = sum_{h!=j} sum_i weight_i * ||x_{ih}||₂`, margin `h_j = ||v_j||₂ - b_j`, total weight `W>0`.
- At most one margin is positive. If `h_j>0`, the mean is `z_j = h_j v_j/(W ||v_j||₂)` on page j and zero elsewhere. If all margins are nonpositive, the component becomes unresolved.

The proof constructs the sample-support subspace as a product of origin-glued Euclidean orthants and uses a global nonexpansive coordinate deletion map, so the conclusion concerns the **full BHV tree space**, not only paths restricted to observed orthants. An explicit forbidden compatibility triple certifies when this class test fails. Small input perturbations change each page margin by no more than their weighted norm displacement.

**Rational fast path.** If every page is one split (each component is a clique), write `A_s=sum_i w_i length_i(s)`, `A=sum_s A_s`. Then split `s` appears iff `2 A_s>A`, at length `(2A_s-A)/W`. This admits polynomial Turing-bit complexity for rational inputs and can disagree sharply with ordinary frequency majority. The more general formula requires square roots: it has polynomial arithmetic operation count and an exact algebraic representation, but **no polynomial Turing-bit guarantee is claimed for arbitrary radical-sum comparisons**.

The original question asks for a much broader comparison of geometric, strict, majority, and Bayesian consensus. That problem, including general BHV mean optimization, is not settled. General split-weight sufficiency conditions were already established by Anaya et al. (2020); see `PRIOR_WORK.md`.

## Artifacts

- [`docs/paper.pdf`](docs/paper.pdf), [`docs/paper.tex`](docs/paper.tex): manuscript and paper-level proofs, including a strict non-clique example.
- [`checks/consensus.py`](checks/consensus.py): exact rational clique fast path, Python standard library only.
- [`checks/multipartite.py`](checks/multipartite.py): exact symbolic multipartite extension (requires SymPy 1.14).
- [`checks/verify.py`](checks/verify.py), [`checks/verify_multi.py`](checks/verify_multi.py): exact graph, spider, wedge, robustness, and example tests.
- [`lean/`](lean/): pinned Lean/Mathlib source; **28** independent Challenge/Solution targets; no admitted proofs in source/Solution, intentional holes only in Challenge.
- [`PROOF_MAP.md`](PROOF_MAP.md), [`PRIOR_WORK.md`](PRIOR_WORK.md), [`SUBMISSION.md`](SUBMISSION.md): detailed correspondence, prior-work audit, and Palomar workflow.
- `submission.zip`, `MANIFEST.sha256`, `submission.zip.sha256`: deterministic review package and hashes.

## Reproduce

```sh
python -m pip install -r checks/requirements.txt
python checks/verify.py
python checks/verify_multi.py
python checks/consensus.py < checks/example.json
python checks/multipartite.py < checks/multipartite-example.json
python lean/scripts/sync_palomar.py --check
python checks/package_check.py
```

**Formalization limitation:** the Lean draft proves arithmetic and explicitly conditional metric-transfer statements, not an end-to-end concrete BHV metric model. It has **not** been compiled or kernel-checked. Comparator, NanoDa, executable axiom audit, external Palomar submission, and publication-priority review remain pending. The exact boundary is in `PROOF_MAP.md`.
