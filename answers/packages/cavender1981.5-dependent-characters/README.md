# Exact parsimony tests with dependent groups of characters

**Claimed · `cavender1981.5`. All ten original Lean targets are verified.** Prespecified groups may contain arbitrarily dependent characters and may respond to earlier groups. The original fixed-null parsimony rejection statistic has an exact worst-case calibration, attained by actual stationary quartet character marginals. A class with binomial-dominated group counts retains the independent-character calibration while permitting positively dependent neighboring indicators.

[Cavender (1981), p. 228](https://doi.org/10.1016/0025-5564(81)90087-0) asks for a biologically sensible weakening of independence between characters, giving correlated teeth and claws as an example. Prespecified groups with a shared developmental or adaptive cause provide such a model. This is a complete unpublished **Claimed** answer. No complete published calibration answer to the literal statistical question was verified. General concave envelopes and grouped resampling are credited as prior methods.

[Paper PDF](docs/paper.pdf) · [Source/model audit](docs/AUDIT.md) · [Credits](docs/CREDITS.md) · [Machine receipt](checks/kernel-verification.json)

The source displays the rejection region as a union on both pp. 218 and 224, so the statistic is `max(N1,N2)−N0 > r`, with inclusive integer threshold `k=r+1`. The adjacent p. 218 prose says “both”; the artifact follows the repeated displayed formulas. Ordinary sampling and a fixed sample of nonconstant patterns are separate experiments. The latter does not reinterpret Cavender's unknown-total-sample formulas.

| Result | Original Lean targets | Status |
| --- | --- | --- |
| Actual one-character bounds and witnesses | `ordinary_cap`, `four_blocks`, `site_bounds`, `witness_masses` | Proved for the original transition kernels and full patterns |
| Sharp adaptive-group calibration | `event_domination`, `interpolate_mean`, `sharp_module_test` | Proved, including an explicit attaining full-pattern process |
| Count-dominated calibration | `classical_calibration`, `neighboring_dependence` | Proved, with an actual binomial-count cyclic construction |
| Single unrestricted group | `one_module` | Proved: `min(1,b*q/k)` |

Full pinned build, all ten target axiom audits, the whole-library audit of **503 declarations**, and **both NanoDa and Lean default-kernel replays** pass. There are no solution admissions, custom axioms or `native_decide`. Only the independent Challenge has ten intended placeholders; no placeholder enters Solution's dependencies. The permitted foundations are `propext`, `Classical.choice` and `Quot.sound`.

The original and current toolchain, Lake configuration, manifest and Comparator configuration are identical: Lean `v4.37.0-rc1`, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, and both enabled kernels. The only definition-text repair quotes the reserved binder `λ` as `«λ»`, independently in both copies. All original mathematical expressions and theorem quantifiers are retained. Every Lean source is hashed in the source receipt.

The formal proof follows the finite corner, upper-hull, count-marking and backward-conditioning arguments. The [audit](docs/AUDIT.md) explains the supporting-line proof, the exact uniform-subset realization for adaptive attainment, and the separate cyclic realization for count-dominated attainment. No moment, hull-attainment or full-pattern realization oracle is assumed. An additional proved bridge identifies the witness with a concrete quartet law with valid edges.

Run from this directory:

```sh
python3 -B checks/verify.py
python3 -B checks/independent_verify.py
python3 -B checks/calibrate.py
python3 -m pip install -r checks/requirements.txt
python3 checks/source_audit.py
cd lean
lake build
lake env lean scripts/Audit.lean
python3 ../checks/route_check.py check ../docs/paper_routes.tsv --deps .lake/route_deps.tsv
lake env lake comparator --config=palomar/DependentQuartets/comparator.json
```

The original checker passes 400 hull comparisons, 184 complete policy calibrations and 192 site corners. A separate exact-fraction checker evaluates 170 actual transition laws, 60 sharp full-pattern joint laws, 22,754 positive joint outcomes, ten adaptive replays, and two binomial-total laws with dependent neighbors. All full-pattern marginals and count distributions agree. Two negative controls confirm that uniform-subset and cyclic constructions generally give different joint laws.

For 30 ordinary characters and Cavender's `r=13` (`k=14`), singleton groups give `0.00817919`; fifteen arbitrary pairs give `0.0596030`; one unrestricted group gives `15/28`. These are model calibrations, not measured biological frequencies. The implementation's `O(N²)` arithmetic and bit complexity, partition-refinement and singleton-module deductions are mathematical or executable arguments outside the ten original Lean targets.

[Challenge](lean/palomar/DependentQuartets/Challenge.lean) · [Solution](lean/palomar/DependentQuartets/Solution.lean) · [Metadata](lean/palomar/DependentQuartets/formalization.yaml) · [Portable archive](submission.zip)

Prepared and reviewed with OpenAI Codex agents; no independent human review or source-author endorsement is claimed.
