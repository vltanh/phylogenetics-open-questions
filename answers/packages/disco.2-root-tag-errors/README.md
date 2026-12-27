# Consistency and error budgets for DISCO pipelines

[Question](../../../questions/disco.2.json) · [Draft](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/REPORT.md) · [Credits](docs/CREDITS.md)

Rare families with many copies can overturn raw quartet scores, internode distances and concatenated likelihood, even at arbitrarily small family error probabilities. Coverage, copy counts and column counts give quantitative consistency and sample bounds. Family normalization has sharp coverage thresholds. With exact binary families and overlap tags, arbitrary roots preserve full coverage without loss and allow consistent ASTRAL-DISCO under sufficiently low heterogeneous loss.

The error bounds assume exact gene trees. For ASTRID-DISCO a sharp range bound controls distance bias, and small combined rates suffice for exact greedy balanced minimum evolution. CA-DISCO admits a positive loss regime under separated site laws and global likelihood fitting. The counterexamples use distributions over legal histories with ancestral duplications. General loss rates, other causes of gene tree discord and heuristic search quality are outside these guarantees.

## Reading the bounds

* For raw scores, compare correct coverage with the expected minimum copy count on affected families. A family can contribute repeated votes for a wrong resolution of the same quartet.
* For normalization, a marginal error probability below half the oracle coverage probability suffices. The conditional bound uses the ratio of oracle coverage to the sum of oracle and potential coverage.
* For internode averages, bias is bounded by the distance range times the affected copy budget divided by the larger population coverage.
* For concatenation, clean quartet coverage and pattern separation must dominate the log likelihood cost of affected columns. Missing taxa are marginalized, including in small fragments.

## Verification

Lean proves the quartet margin, sample bounds, almost sure comparison and score transfer, the arbitrary-root pruning invariant for Algorithm 1, mark bounds under conditional hazards and moment assumptions, internode bias and concentration, and the likelihood comparison under mask separation. The paper supplies the process construction, site-model separation examples, biological interpretation of masks, tree search arguments and counterexamples.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Use Python with PyYAML and the pinned Lean toolchain.

```sh
python3 checks/verify.py
python3 checks/package.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
```

The construction checker tests the paper and cached-size conventions separately. With TreeSwift installed, `python3 checks/verify.py --upstream /path/to/disco.py` compares the overlap examples with `tag` and `decompose` from the [pinned implementation](https://github.com/JSdoubleL/DISCO/blob/e22ded463331fa3c9dac01ed9416fce9755045b5/disco.py). The optional test requires the source digest embedded in the checker. It supplies the root edge and checks the emitted fragments before size filtering.

[Lean guide](lean/README.md) · [Challenge](lean/palomar/DiscoErrors/Challenge.lean) · [Solution](lean/palomar/DiscoErrors/Solution.lean) · [Lean source archive](submission.zip)
