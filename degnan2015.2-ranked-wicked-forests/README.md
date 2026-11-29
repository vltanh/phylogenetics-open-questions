# Five taxa are sufficient and necessary for a ranked wicked forest

**Question:** `degnan2015.2`, posed in Section 4 of [Degnan–Rhodes (2015)](https://doi.org/10.1016/j.tpb.2015.08.007). The published example has ten taxa; the minimum was left open.

**Result:** the exact minimum is **five**. Two species trees with different unranked labeled topologies form a reciprocal pair:

- `S = (((a,b),c),(d,e))`, with mergers ordered youngest first as `de, ab, abc, abcde`.
- `T = ((a,b),(c,(d,e)))`, with mergers ordered youngest first as `ab, de, cde, abcde`.

Both use consecutive speciation intervals `log(1000/999), log(1000/999), log(10/9)`. All are strictly positive. Each tree generates the other's matching ranked topology with probability `941691802563/100000000000000`, exceeding its own matching probability `468682306229/50000000000000` by exactly **`865438021/20000000000000 > 0`**. The probability gap is about `0.00004327190105`.

The entire three-variable region for this pair is also characterized by an explicit polynomial inequality, separately applicable to each member's interval vector. The construction therefore persists on an open set of positive branch lengths. The definition requires the rival to beat the matching ranked gene tree; it does not require it to be the globally most probable gene tree.

[Draft paper](docs/paper.pdf) · [Paper source](docs/paper.tex) · [Lean definitions](lean/RankedForests/Defs.lean) · [Lean draft proofs](lean/RankedForests/Main.lean) · [Independent exact checker](checks/verify.py)

## Verification status

The mathematical calculations were checked with exact rational arithmetic. A separate 431-state continuous-time Markov chain agreed on all 180 ranked-gene-tree probabilities for both species trees. Both distributions also sum **symbolically** to one. All **335** ordered comparisons through four taxa have exact nonnegative Bernstein certificates, so the minimum theorem includes the complete lower bound.

The Lean code is a **source-audited, uncompiled draft**. No kernel check or Palomar comparator run is claimed. Implementation files contain complete proofs with no `sorry`, additional axioms, or native evaluation. The finite proofs use kernel `decide`; their resource requirements remain unmeasured. Only the separate Challenge contains intentional proof holes.

The formal probability definition is the standard finite ranked-history likelihood, computed from lineage partitions and allowed coalescent mergers. The paper derives its continuous-time interpretation. A separate measure-theoretic coalescent process and its equivalence to this finite likelihood have not been formalized.

## Paper–Lean correspondence

| Paper claim | Lean declaration |
|---|---|
| Four general five-taxon likelihood polynomials | `five_polynomials` |
| Explicit positive-length parameters and exact probabilities | `witness_parameters`, `witness_values`, `five_wicked` |
| Complete finite lower certificates | `small_certificates` |
| Nonnegative-basis certificate soundness | `certificate_nonneg` |
| Every ranked gene tree is dominated by the matching tree for `n < 5` | `small_dominance` |
| Exact minimum of five taxa | `minimum_taxa` |
| Exact three-variable reciprocal region | `pair_region` |
| Boundary factorization | `collapsed_margin` |

The small-order exclusion is established in earlier literature; this package gives a separate complete finite certificate. The contribution is the five-taxon construction and its exact parameter region. A targeted literature check found no later source giving this minimum, but this is not a publication-priority guarantee.

## Reproduce

```sh
python3 checks/verify.py
python3 checks/verify.py --full-ctmc  # additionally requires numpy and scipy
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/RankedForests/comparator.json
```

The first two Python commands were run successfully. The Lean and comparator commands are instructions for the next verification stage; they were not run in this work. Lean/Mathlib are pinned to `v4.37.0-rc1`.

## Palomar package

`lean/palomar/RankedForests/` contains the standalone Challenge, Solution, comparator configuration, and formalization metadata. The submission project path is `degnan2015.2-ranked-wicked-forests/lean`. Challenge and Solution repeat the definitions verbatim from `Polynomial.lean` and `Defs.lean`, with only the namespace changed. The synchronization script checks that fact. The package is assembled for verification/submission; it has not been submitted.

## Remaining questions

The minimum-taxon question is answered in the stated standard coalescent model. A classification of all ranked wicked forests, their maximum cardinalities, and corresponding results with heterogeneous population clocks are not claimed here.

The-Anh Vu-Le directed the work. OpenAI Codex wrote the draft, formalization, and computations. Apache-2.0, following the repository license.
