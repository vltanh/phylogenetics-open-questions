# A compatible-input obstruction for exact-ratio Quartets MaxCut

**Partial — catalogue question `qmc.2` (Snir and Rao, 2010).** The ideal QMC rule that exactly maximizes its good-edge/bad-edge cut ratio can irreversibly discard correct quartet information even when every input quartet belongs to one tree. This directory gives a sharp six-taxon certificate, an unweighted thin construction for every number of taxa, and an explicit stronger limiting family.

The result concerns the **exact-ratio rule**. An approximate or randomized MaxCut implementation can choose another cut, so this is not a claim that every published implementation follows the bad split. Running time and the tight worst-case agreement ratio remain open here.

## Results

Start with three compatible quartets:

```
02|14, 01|25, 03|15.
```

The tree whose three cherries are `03`, `14`, `25` displays all three. The unique maximizing good/bad-ratio split is instead `{1,4,5}|{0,2,3}`. It has 10 crossed good edges and 2 crossed bad edges, for ratio 5; all other nontrivial splits have ratio at most 4. The split satisfies the first and third quartets and violates the second. Every completion retaining it therefore displays exactly two, against optimum three.

The general construction replaces labels `0,...,5` by classes of sizes `(t,1,a,b,b,a)` and includes every transversal copy of each of the three quartets. All parameters are positive integers.

| Property | Exact value or condition |
|---|---|
| Number of taxa | `t + 1 + 2a + 2b` |
| Number of quartets and optimum | `ta(a + 2b)` |
| Thinness | At most one input quartet on every four-taxon support |
| Taxon activity | Every taxon occurs in the input |
| Compatibility | All inputs belong to the explicitly constructed tree |
| Condition for the unique bad split | `4b² − ab − 2a² > 0` |
| Forced displayed count | `2tab` |
| Agreement / optimum | `2b / (a + 2b)` |

Taking `a=b=1` gives **every `n≥6`**, with `3(n−5)` input quartets and forced ratio `2/3`. This uses no inactive padding taxa.

For the stronger limit, start `(a₀,b₀)=(1,1)` and iterate

```
aₖ₊₁ = 19aₖ + 32bₖ
bₖ₊₁ = 16aₖ + 27bₖ.
```

The invariant is `4bₖ²−aₖbₖ−2aₖ²=1`. With `Wₖ=aₖ+2bₖ` and `λ=(7−√33)/2`, the actual finite-instance ratios satisfy

```
0 < 2bₖ/Wₖ − λ < 2/(5Wₖ²),    Wₖ ≥ k+3.
```

Thus the worst-case ratio of the ideal rule is **at most `λ ≈ 0.6277187`**, even on compatible, thin, unweighted input. This is an upper bound, not a claimed matching guarantee. The second recurrence pair `(51,43)` already gives 190 taxa, 6,987 quartets and ratio `86/137`. The smaller pair `(7,6)` gives 28 taxa, 133 quartets and ratio `12/19`.

## Why the proof is robust

A quartet `ab|cd` contributes good edges `ac,ad,bc,bd` and bad edges `ab,cd`. The objective is the ratio of crossed graph edges, not the ratio of satisfied to violated quartet counts.

For the weighted seed `(p,q,p)`, every cut satisfies

```
(4p+q)B − qG ≥ 0
```

when `4p²−pq−2q²≥0`. The paper lists all 64 oriented cut values through 17 exact polynomial rows. Under the strict inequality the only equality cases are the desired split, its complement and the two trivial cuts. A true split crosses the bad candidate exactly at the threshold, proving sharpness of the seed classification.

A representative-counting identity transfers this certificate to the unweighted classes. It includes trivial projected cuts and never divides `0/0`. Equality forces every class to be monochromatic and leaves only the bad split. Every input quartet then has a 2–2 outcome; no deferred records reach recursion, so the completion cannot improve the score.

## Paper and formalization

- [`docs/paper.tex`](docs/paper.tex) and [`docs/paper.pdf`](docs/paper.pdf): self-contained draft paper.
- [`lean/RatioObstruction/Defs.lean`](lean/RatioObstruction/Defs.lean): explicit quartets, taxa, graph scores, compatible split systems and recurrence.
- `Seed.lean`: the finite weighted certificate and sharp threshold.
- `Clone.lean`: representative counting, the equality case and the unique ratio maximum.
- `Splits.lean`: compatibility, thinness, activity, exact forced agreement and every order.
- `Arithmetic.lean`: integer invariant, growth, limiting constant and error estimate.
- `Main.lean`: the finite-instance ratio and admissible Pell instances.

The statements use compatible split systems, the standard representation of unrooted tree edge splits. Quartet display means that an included split separates the two indicated pairs. The concrete source has the three class-pair branches `03`, `14`, `25`; a binary tree is obtained by refining within each class. This mathematical tree interpretation is explicit. The project does not claim a separately formalized graph-library correspondence or an execution model for a particular randomized QMC implementation.

**Verification status:** source-reviewed Lean draft, **not compiled or kernel checked**. No Comparator or NanoDa run has been performed. The proof library and Solution contain no proof holes or custom axioms; the Challenge deliberately has statement placeholders. “Partial” describes the mathematical scope, and does not imply acceptance by a proof checker or Palomar.

The proof was independently reviewed for the finite certificate, clone equality case, compatibility, exact score and Pell arithmetic. Static auditing checks module headers, the dependency pins, shared definitions, exact Challenge/Solution headers, metadata and absence of forbidden proof constructs. Those checks cannot establish that Lean elaborates.

## Reproducible checks

```sh
python checks/verify.py
python lean/scripts/sync_challenge_defs.py --check
```

The standard-library Python checker uses integers and exact fractions. It verifies all 64 seed cuts, independently generates all 105 labelled six-leaf binary trees, exhaustively checks six small expanded inputs, verifies thinness and activity, and checks twelve exact recurrence steps. [`checks/results.json`](checks/results.json) records the full cut certificate and results. The literal tree enumeration verifies optimum 3 and score 2 for every tree containing the bad split. No numerical optimizer is trusted by the proof.

For the later mechanical checking stage:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

Then run the pinned official Palomar Comparator/NanoDa workflow with the supplied configuration. These commands and service checks have **not** been run. Lean and Mathlib are pinned to `v4.37.0-rc1`; the full dependency manifest is supplied.

## Palomar layout

[`lean/palomar/RatioObstruction/`](lean/palomar/RatioObstruction/) contains the Mathlib-only Challenge, the separately imported Solution, the Comparator configuration and schema metadata. The Challenge definitions are copied byte for byte from `Defs.lean`. The metadata identifies the source-review-only status and the tree/split interpretation. The submission project path is `qmc.2-compatible-ratio-obstruction/lean`.

## Literature and repository audit

The untouched target is [`qmc.2`](https://doi.org/10.1109/TCBB.2008.133). Its graph semantics were checked against the primary [Snir–Yuster author manuscript, §2.2](https://math.haifa.ac.il/raphy/papers/quartets.pdf) and the [Snir–Rao 2012 article, §2.1.1](https://doi.org/10.1016/j.ympev.2011.06.021). The initial 2010 author PDF endpoint was unavailable, and that retrieval limit is recorded rather than concealed.

The repository scan covered the main tree, available branch names and 286 PR records. Prior PR #201 targets `davidson2018.1`, a guarded algorithm on efficient quartet systems; it is credited and excluded from our work. Its parked searches did not establish this compatible-input obstruction. We do not claim the new inputs are efficient quartet systems or repackage the prior guard theorem. See [`RESEARCH.md`](RESEARCH.md) for the distinction and bounded novelty search.

A screened separate question, `snir2012.2`, has substantial later literature resolution: [Arvanitakis, Chatziafratis, Luo and Makarychev (STOC 2026)](https://arxiv.org/abs/2604.17461) give optimal linear-sample approximate reconstruction under their stated sampling and noise model. That result is credited, not claimed as new work here. It does not imply an adversarial compatible-input guarantee for exact-ratio QMC.

## Status and remaining work

The intended PR label is **Partial**. The new claim is the explicit and arbitrarily large exact-ratio obstruction, with sharp seed threshold and the stated limiting bound. Historical novelty remains subject to expert review. The tight ideal-rule worst-case ratio, behavior of specific heuristic implementations, random-sampling guarantees outside the cited models, and running time remain open in this work.

License: Apache-2.0, as in the repository. The mathematical draft, Lean sources and checker were produced through an AI-assisted research session; no human line-by-line proof review or Palomar submission is asserted.
