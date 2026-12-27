# Approximation limits for gapless local alignment under information content

[Akutsu, Arimura and Shimozono](https://www.jstage.jst.go.jp/article/ipsjdc/3/0/3_0_174/_pdf) ask for a constant approximation fraction for gapless alignment under pure average information content. The answer to [akutsu2000.1](../../../questions/akutsu2000.1.json) depends on the complexity assumption.

Even for equal-length binary strings with uniform background, any deterministic polynomial-time constant approximation fraction implies $\mathrm P=\mathrm{NP}$. A randomized polynomial-time algorithm with an expected constant fraction implies $\mathrm{RP}=\mathrm{NP}$. For fixed positive rational background, randomized rounding gives an expected fraction of order $1/M$ for at most $M$ distinct windows per row. For fixed alphabet size, column enumeration gives $1/L$ at width $L$.

## Why arbitrary shifts matter

The reduction represents a label by a region of a binary string. Every data region is followed by a separator as long as the window, so a shifted window meets data from at most one label. Tiles encoding different projected labels use different prime periods. Their correlation stays small even when boundaries differ between rows. The squared column imbalances can therefore be large only if many edge projections agree.

See the [paper](docs/paper.pdf), [source](docs/paper.tex) and [references](docs/CREDITS.md). The hardness input is [Theorem 33 on Label Cover](https://publications.rwth-aachen.de/record/1000028/files/1000028.pdf#page=27).

## Verification

Lean proves the finite binary reduction for right-regular projection games, existence of parameters, score separation for every legal offset and the random-tape threshold test. It proves the quadratic bounds, Walsh identities, directional decoding, column comparison and transfer from a quadratic machine. Label Cover hardness, polynomial size and runtime, SDP optimization and hyperplane rounding are manuscript arguments. The machine existence propositions in MachineGoals are unproved and outside the registered theorem list.

The [binary reduction](lean/WindowEntropy/Parameters.lean) instantiates the [score gap](lean/WindowEntropy/Gap.lean). The [integer test](lean/WindowEntropy/Test.lean) bounds the probability of passing on uniformly sampled tapes. The [machine transfer](lean/WindowEntropy/Results.lean) assumes a polynomial algorithm for the quadratic objective. The specifications `entropy_approx`, `two_binary` and `column_guarantee` there record the open implementation proofs. The [Challenge](lean/palomar/WindowEntropy/Challenge.lean) and [Solution](lean/palomar/WindowEntropy/Solution.lean) state the [comparison targets](lean/palomar/WindowEntropy/comparator.json).

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Reproduction

Run from the package directory with NumPy, CVXPY and Clarabel available.

```sh
python3 -B checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The checks enumerate all offsets of short binary examples, compare column and SDP candidates to exhaustive optima and test the Walsh and projection identities. The example `solve(strings,length,background)` takes positive rational background probabilities summing to one and returns windows. It compares candidates by rational products. The SDP solver and sampled signs illustrate the rounding algorithm numerically. The optional `column_limit` defaults to 5 to bound factorial search. Call `best_column` directly for exhaustive letter orders on any fixed alphabet.
