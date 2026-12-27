# Verification and limitations

## Executed

The analytic argument, the feasibility of independent copies, the convex rounding construction, and the quantitative reduction were reviewed by the research agent and coordinating agent. The paper's bit-complexity argument uses exact integer score comparisons for fixed rational mass and extends to rational schedules of polynomial numerical height.

`checks/verify.py` exhaustively tested all multisets of three binary length-three rows with width two, two copies, and masses 0, 1/2, and 2. It performed 23,040 replicated-alignment checks, 69,120 exact group comparisons, 360 optimum-equality checks, and 38,144 approximation-transfer checks. It also evaluated 182 scalar boundary/grid cases and 1,045 exact rational pseudocount identities. Detailed results are in `checks/results.json`.

`checks/verify_sources.py` checks the standalone definition copy, exact Challenge/Solution statement correspondence, the theorem map, and absence of `sorry`, `admit`, or new `axiom` declarations in the library and Solution. It records source hashes.

## Lean verification

The build passed on the pinned Lean and Mathlib v4.37.0-rc1. The transitive declaration
audit accepted only `propext`, `Quot.sound`, and `Classical.choice`. Comparator replay
verified all 22 targets against the independent Challenge in Lean and Nanoda using the
exported environments.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/AkutsuPseudocount/comparator.json
```

## Exact scope

The Lean targets express the seven numbered mathematical statements in the paper. They include normalized empirical profiles of actual feasible substring choices, independent starts for copied rows, score-preserving collapse, the dimension-free KL sandwich, and quantitative approximation transfer.

The computational no-PTAS conclusion is an ordinary paper argument using the published hardness theorem from Akutsu, Arimura, and Shimozono (2007), Theorem 4.1. The prior reduction, P/NP/PTAS machine definitions, and the operation/bit-count accounting are not formalized. No opaque assumption of the desired pseudocount hardness appears in the Lean definitions or proof library.

The lower scalar coefficient is proved optimal by substituting scalar input zero. No stronger claim that a normalized KL extremal limit has been formally checked is made.

## Boundaries that matter

- The total mass is background-proportional; the scoring background has strictly positive coordinates.
- The computational consequence already holds on binary uniform backgrounds with fixed rational mass.
- The schedule extension requires a computable dilution modulus and polynomial numerical height of the rational mass, not merely a short binary representation of its numerator and denominator.
- Replication depends on approximation tolerance. This is a PTAS reduction, not an L-reduction.
- Copies independently choose their starts; collapse is proved rather than imposed as an input promise.
- Motif length is unrestricted, as in the published hardness premise.
- Other scoring conventions, non-background priors, and nonvanishing smoothing fractions remain outside this result.

## Primary sources checked

1. Akutsu, Arimura, and Shimozono, *On approximation algorithms for local multiple alignment* (RECOMB 2000), DOI 10.1145/332306.332311: catalogue question provenance.
2. The same authors, *Hardness Results on Local Multiple Alignment of Biological Sequences*, Information and Media Technologies 2(2), 514–522 (2007): §2 objective and input model, Theorem 4.1 binary uniform-background hardness, and §6 repeated pseudocount question and motif-length caveat. https://www.jstage.jst.go.jp/article/imt/2/2/2_2_514/_pdf
3. Sason and Verdú, *f-Divergence Inequalities*, IEEE Transactions on Information Theory 62(11), 5973–6006 (2016): established functional-domination framework. https://arxiv.org/abs/1508.00335

The literature search did not locate a direct complexity result that supersedes the stated pseudocount subcase. This is a bounded search, not an exhaustive novelty certification.
