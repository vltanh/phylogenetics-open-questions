# A sharp population-structure threshold for rooted-triple consensus

Question: **degnan2009.5** (2009), robustness of R* to departures from the coalescent model, especially ancestral population structure.

**Status: partial quantitative extension; source-reviewed, uncompiled Lean proof draft.** The historical fact that population structure can make R* inconsistent is already published and is credited below. This package proves a sharp boundary and a complete observable-law description for the specified conditional-root island model.

## Results

There are any fixed number `D >= 2` of symmetric island demes. During each epoch, each lineage migrates to each other deme at rate `m`, and each colocated pair coalesces at rate `c`. Let `s` be survival through the earlier phase in which only the true pair can coalesce. Initial occupancy at the common ancestor is arbitrary **conditional on that survival**.

For chronological epochs, put `lambda_j = c_j + 2 D m_j`, `e_j = exp(-lambda_j t_j)`, `r_j = c_j/lambda_j`, and

`beta = sum_j r_j (1-e_j) product_(k<j) e_k`.

An epoch with both rates zero is the identity and may be omitted.

| Result | Exact statement |
|---|---|
| Generator reduction | Every transient pair contrast decays at rate `c + 2 D m`; absorption accumulates at rate `c` times that contrast. |
| Complete model image | For true triple `h`, the observable topology-law image is `s(1-beta)/3 * (1,1,1) + (1-s) e_h + s beta * Delta_2`. |
| Sharp R* robustness | The correct triple is strictly most probable for **every** initial occupancy iff `s(1+beta) < 1`; its sharp worst margin is `1-s(1+beta)`. |
| Two-truth ambiguity | Images for two different true triples overlap iff `s(1+beta) >= 1`. Explicit equal-law models give a topology-only error lower bound `1/2`. |
| Three-truth ambiguity | All three images overlap iff `s(2+beta) >= 2`, giving a topology-only error lower bound `2/3`. |
| Optimal epoch order | Sorting epochs by increasing `c/(c+2 D m)` minimizes `beta`; decreasing order maximizes it, among **all** permutations. |

For example, epochs `(e,r)=(1/5,3/4)` and `(1/2,1/4)` have biases `5/8` and `17/40` in their two orders. At `s=2/3`, their sharp margins are `-1/12` and `1/20`: order alone crosses the robustness boundary.

## Scope

The formal model is the explicit five-transient-state generator in the paper and `lean/RstarRobustness/Defs.lean`. The scalar differential-equation proof is mechanized as source, followed by finite epoch composition and finite-simplex geometry. The standard finite-CTMC probability-space construction and the labelled-island lumping interpretation are cited background. Actual labelled-location generators are checked independently for `D=2,...,7`.

The sharpness family permits every conditional initial occupancy and treats `s` as a free parameter. A full species-tree demographic history can restrict which occupancies are attainable. The result does not settle arbitrary asymmetric migration, unequal deme sizes, changing deme assignments, estimation error, or global identifiability of a many-taxon tree.

## Files

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean definitions](lean/RstarRobustness/Defs.lean), [generator proof](lean/RstarRobustness/Generator.lean), [image and robustness proof](lean/RstarRobustness/Geometry.lean), and [epoch ordering proof](lean/RstarRobustness/Epochs.lean).
- [Palomar package](lean/palomar/RstarRobustness/): independent Challenge, matching Solution, Comparator configuration, and v0.4 metadata.
- [Independent checks](checks/verify.py), [formula evaluator](checks/island_rstar.py), and [verification receipt](checks/verification.json).
- [Selection and parked routes](docs/SELECTION.md), [literature audit](docs/LITERATURE.md), [verification details](docs/VERIFICATION.md), and [submission instructions](SUBMISSION.md).
- `submission.zip`, `MANIFEST.sha256`, and `submission.sha256` provide a reproducible source package.

## Reproduce the available checks

```sh
python checks/verify.py
python lean/scripts/sync_submission.py --check
python checks/package.py --check
python checks/island_rstar.py --demes 3 --survival 0.8 \
  --epoch 1 0.1 2 --epoch 0.2 1 0.3
```

The exact checks cover 9,396 full labelled-location generator rows, 28,188 contrasts, 2,808 uniformization laws, 28,996 epoch orders, 8,252 exchanges, 3,780 rational topology laws, 72 overlap cases, and 1,326 randomized decisions. A separate numerical matrix-exponential check covers 136 laws. SciPy is optional for that numerical check; the exact checks use only Python's standard library.

The source synchronizer verifies all **23** target headers and copied definitions. It does not run Lean. The libraries and Solutions contain no source admissions or custom axioms. Challenge holes are intentional.

## Pending machine verification

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RstarRobustness/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`; Mathlib revision is `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Compilation was not required and was not run. Lean elaboration, actual axiom dependencies, Comparator acceptance, and Lean/NanoDa kernel verification remain pending. The prepared archive is not an external Palomar submission or acceptance.

## Prior work

- [Degnan et al. (2009)](https://doi.org/10.1093/sysbio/syp008) pose the robustness question.
- [Slatkin and Pollack (2008)](https://doi.org/10.1093/molbev/msn172) already show anomalous three-taxon gene-tree probabilities under ancestral subdivision.
- [DeGiorgio and Rosenberg (2016)](https://doi.org/10.1016/j.tpb.2016.02.002) already prove that R* can be positively misleading with ancestral population structure.
- [Koch and DeGiorgio (2020)](https://doi.org/10.1093/gbe/evaa022) develop TASTI and general two-deme rate matrices.

The present claimed contribution is the complete sharp image/robustness classification and finite-epoch ordering result in its explicit model, not the already-known existence of inconsistency. Novelty and interpretation require specialist review.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex agents developed and source-reviewed the proof drafts, code, manuscript, and checks. No independent human review or original-author endorsement is claimed. Apache-2.0; see [LICENSE](LICENSE).
