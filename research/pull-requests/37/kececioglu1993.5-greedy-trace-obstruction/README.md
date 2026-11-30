# An unbounded approximation gap for the minimum-cut trace heuristic

**Question:** `kececioglu1993.5`. **Catalogue status:** partial. **Formal status:** source-reviewed, uncompiled Lean draft.

Kececioglu asks whether the minimum-cut greedy heuristic of Section 4.2, or a simple variant, gives a constant-factor approximation for maximum weight trace ([1993 paper](https://doi.org/10.1007/BFb0029800)). This directory gives a counterexample to the specified minimum-immediate-loss rule. The question's allowance for other variants remains open here, as does the broader approximation question `kececioglu1993.4`.

## Result

For every `n ≥ 10`, take singleton sequences `X₀,…,Xₙ₋₁` and one sequence `Y₀ < Y₁`. Give every singleton pair an edge of weight `n`, and give `Xᵢ` one edge to `Yᵢₘₒd₂` of weight `3n+i+1`. Each sequence pair has one edge, so this is a pairwise alignment graph. Every sequence has length at most two, and all positive weights lie in `[n,4n]`.

At each untouched suffix with at least ten singletons remaining, the **unique** minimum-loss column is the least-index singleton alone. Thus the heuristic removes `n−9` singletons and gains zero weight. Every subsequent legal continuation, even an optimal one, has score at most `72n`. A feasible alignment retains the singleton clique and scores at least `n C(n,2)`. Therefore

\[
\frac{\mathrm{ALG}}{\mathrm{OPT}} \le \frac{144}{n(n-1)}.
\]

This gives an approximation-factor lower bound of order `n²`, without adverse tie breaking, long sequences, or an unbounded ratio between positive weights. For each integer factor `K`, the formal statement supplies the concrete size `n = 72K+11` and proves that complete greedy runs exist.

The manuscript is [docs/paper.pdf](docs/paper.pdf), with source [docs/paper.tex](docs/paper.tex).

## Which greedy rule?

A next column is a **nonempty subset of the frontier**. Its loss is the weight of edges from that column to still-unplaced characters outside it. Minimize that loss. In the construction's forced states, there is one connected frontier component and one source supercomponent. Section 4.2's heuristic treats the characters as free when computing the component's candidate cut. Contracting future characters into a sink gives the stated minimum-loss problem.

No particular free vertex is forced onto the output side. A rule that requires a cut separating `Y₀` and `Y₁` with `Y₀` on the output side is different and is not covered. The paper also does not claim general inapproximability of maximum weight trace. The precise primary-source interpretation is recorded in [SOURCE_NOTES.md](SOURCE_NOTES.md).

## Proof and formal boundary

The proof compares every legal column with a singleton column. If a column omits `Y₀` and contains `c ≥ 2` singleton vertices, its loss exceeds `n(r+3)`, where `r` is the number remaining. If it includes `Y₀`, its loss is bounded by a polynomial in the counts of selected even and odd indices. That polynomial is separately concave, and all four corner values exceed `r+3`. Each singleton column costs at most `n(r+3)`, and the increasing matching weights make the least index uniquely cheapest. After the forced prefix, the remaining edges have total weight at most `72n`.

The Lean definitions implement the finite column model directly, with no hypotheses asserting the desired score bound:

| Definition | Meaning |
| --- | --- |
| `State`, `Column`, `Valid` | Unplaced singleton indices, next `Y` position, and a legal nonempty frontier column |
| `loss`, `gain` | Exact clique and matching edge counts for a column |
| `Run` | A complete sequence of arbitrary legal columns |
| `GreedyRun` | A complete run minimizing loss at every step |
| `ControlledRun` | Minimum loss on the forced suffix states, with arbitrary continuation elsewhere |
| `Alignment`, `alignmentScore` | A legal column assignment and its literal clique/matching score |

The proof modules establish the unique cuts, parity balance, arbitrary-tail potential bound, complete-run existence and termination, and the explicit feasible alignment. The Challenge and Solution restate identical theorem types using the same canonical definitions. The paper's source-algorithm interpretation and graph-to-column semantic explanation remain prose bridges; a general graph library or a general `Run`–`Alignment` equivalence is not formalized. No external hardness reduction is assumed.

**Verification status:** the supplied proof scripts have no solution `sorry`, `admit`, or added `axiom` declarations. They have been reviewed at source level by separate agents. They have **not** been compiled, kernel checked, audited for dependencies, or run through Palomar Comparator/NanoDa. “Source-reviewed draft” does not mean Lean-verified.

## Checks performed

The independent [checks/check_graph.py](checks/check_graph.py) builds the literal weighted edge list; its minimizer is selected from direct edge sums rather than from the paper's formula. For `10 ≤ n ≤ 14`, it checks all 15 forced suffix states and all **116,721** legal frontier columns. It also optimizes arbitrary nine-singleton continuations by exhaustive dynamic programming, checks **484,395** tail columns against the exact loss formula, and checks **136,383** integer points in the rectangle inequality. All checks passed. The recorded output is [checks/graph_checks.json](checks/graph_checks.json).

The package checker verifies matching Challenge/Solution signatures, independent imports, pinned configuration, and the absence of proof holes in solution sources. These are source checks, not a substitute for compilation.

```sh
python3 checks/check_graph.py
python3 checks/check_package.py
```

## Palomar package

Use project path `kececioglu1993.5-greedy-trace-obstruction/lean`. The submission directory is [lean/palomar/GreedyTrace](lean/palomar/GreedyTrace):

| File | Purpose |
| --- | --- |
| `Challenge.lean` | Five statements, importing only the theorem-free definitions module |
| `Solution.lean` | The identical five declarations, proved from the library |
| `comparator.json` | Comparator configuration and standard permitted axioms |
| `formalization.yaml` | v0.4 metadata, scope, provenance, and uncompiled status |

Lean and Mathlib are pinned to `v4.37.0-rc1`; the dependency manifest follows the reference layout. The package is prepared for submission, with the following verification steps **still pending**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/GreedyTrace/comparator.json
```

The only intentional proof placeholders are in the Challenge. A future build must report no placeholders in the Solution or its proof imports.

## Layout and research record

`lean/GreedyTrace/Defs.lean` contains the canonical model. `Base` proves edge-budget bounds; `Numeric` proves the cut polynomial inequality; `Cuts` proves uniqueness; `Prefix` proves interval balance and the forced-prefix bound; `Termination` supplies finite-minimum existence and the decreasing measure; `Main` supplies the five public results. The [attempt log](ATTEMPTS.md) records the stalled indel-LP direction and the pivot to this problem.

This target was chosen because it is an explicit 1993 question with a concrete local rule, and the counterexample settles the rule on a restrictive, practically interpretable class. A search of primary sources and independent reading of the original algorithm support the interpretation; no claim of bibliographic priority is certified. No source author has endorsed the result, and no human mathematical review has been completed.

The-Anh Vu-Le directed the work. OpenAI Codex agents using GPT-6 Astra Pro developed the construction, manuscript, Lean draft, and packaging; separate agents reviewed the source interpretation and mathematical proof and wrote the independent literal-graph checker. This is an AI-assisted research draft requiring human review.

License: Apache-2.0, as in the repository.
