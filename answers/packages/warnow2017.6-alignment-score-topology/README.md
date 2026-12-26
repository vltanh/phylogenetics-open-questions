# Alignment scores can vary independently of the inferred tree

[Question](../../../questions/warnow2017.6.json) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/REPORT.md) · [Sources](RESEARCH.md)

For a gapless reference with $n\ge 4$ taxa, the attainable limiting pairs of total-column score $C$ and pair recall $R$ satisfy exactly

$$
0\le C\le R\le C+(1-C)\frac{n-2}{n}.
$$

Fix any reference topology. At any positive tolerance a single gapless reference with distinct rows serves the entire triangle. Each candidate approximates its requested point to that tolerance, with pair precision also within tolerance of the requested recall. At each point the candidate alignment can favor any prescribed binary topology under both maximum parsimony and common-mechanism Jukes–Cantor likelihood. Different candidates on the same input strings can therefore reverse either ranking.

A separate parsimony certificate assigns each reference split the number of complete binary characters supporting it. The sum of the weights of the missed splits cannot exceed the reference score minus a columnwise lower bound, plus the allowed score slack. This guarantee requires a specified reference tree. Whether it predicts rankings on the original Indelible runs remains open.

## Verification

[Lean definitions](lean/AlignmentScores/Defs.lean) · [Proof library](lean/AlignmentScores/Main.lean) · [Challenge](lean/palomar/AlignmentScores/Challenge.lean) · [Solution](lean/palomar/AlignmentScores/Solution.lean) · [Comparator](lean/palomar/AlignmentScores/comparator.json) · [Alignment](lean/palomar/AlignmentScores/formalization.yaml) · [Archive](submission.zip)

From the package root, use Python 3.11 or later and the pinned Lean toolchain.

```sh
sha256sum -c MANIFEST.sha256
python3 checks/package.py
python3 checks/verify.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
python3 checks/comparator.py
```

The [finite tests](checks/verify.py) compare direct residue-level counts with split and offset formulas, exhaustively score small trees, test rank reversals and certificate equality, and check likelihood envelopes with exact rational arithmetic.
