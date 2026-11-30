# Best split selection for profile refinement

**Result status: Partial.** See [STATUS.md](STATUS.md) for the established result, unresolved part of the original question, and decision to move on.

**Question:** `berger1991.2` (Berger–Munson, 1991): can more selective grouping replace random refinement splits, including evaluating every bipartition and following the best?

**Result:** choosing the best split can be NP-complete even when every fixed split has only three possible profile alignments. The strongest construction has a fixed four-residue alphabet, a fixed residue metric, positive gap cost, length-two rows and two alignment columns, with adjacent opposite-profile gaps forbidden. It isolates split selection from the known hardness of aligning general profiles.

## Exact results

For pair weights `w_ij`, substitution costs `d_ij`, and positive or zero gap cost `g`, let

`C = Σ w_ij d_ij`, and `B(S) = Σ_{i,j crossing S} w_ij (d_ij − 2g)`.

The complete list of profile alignments is `D`, `HV`, `VH`. Their costs are `C`, `C−B(S)`, `C−B(S)`. The optimal cost for the chosen split is therefore `C−max(0,B(S))`. Positive improvements correspond exactly to positive signed cuts, and every positive-gain cut is proper.

| Input class | Outcome |
|---|---|
| Two residue types; mismatch3, match0, gap1; arbitrary nonnegative pair weights | Splitting by residue type is optimal. For monochromatic input, any proper split followed by `D` is optimal. |
| Three fixed residue types; the same fixed costs; pair weights in `{0,1}` | Best split selection is NP-complete. |
| Four fixed residues; common guard column; fixed metric with data-distance6 and guard-distance3; gap1; weights in `{0,1}` | Best split selection is NP-complete even with adjacent `HV` and `VH` forbidden. |
| Unweighted SP; growing residue alphabet; input substitution metric with distances in `{0,2,3}`; gap1 | Best split selection is NP-complete. |
| Unweighted SP; growing data alphabet with distances5/6; common guard at distance3; gap1 | Best split selection is NP-complete with adjacent `HV` and `VH` forbidden. |
| Every positive-weight substitution costs at most two gaps | No split can improve the initial column. |
| Unweighted SP on a fixed alphabet | The additional count-vector prototype enumerates polynomially many vectors for fixed alphabet size; this implementation observation is outside the Lean targets. |

For the three-letter reduction, replace every graph edge `uv` by a three-edge path `u–b_e–c_e–v`, assigning letters `A,B,C,A`. Each path contributes at most `2 + 1{u and v are separated}` cut edges. Putting its two internal vertices opposite their respective endpoints attains that bound. With `m` original edges, the alignment starts at cost `9m`, and its optimal one-step cost is exactly **`7m − MaxCut(G)`**. The Lean statement includes a proper split and a literal legal alignment path, rather than assuming a refinement oracle.

For the stronger guarded construction, append the common residue `G` to every row. Different data residues have cost6, guard–data pairs have cost3, matches cost0 and a gap costs1. The only allowed profile paths are `DD`, `HDV`, `VDH`. A crossing row pair costs5 on either shifted path, so each graph edge again saves exactly one. The initial cost is `18m`, and the optimum is **`16m − MaxCut(G)`**. This construction uses a fixed four-letter metric and no adjacent opposite gaps.

The final construction also removes pair weights: give each graph vertex its own data residue, set data distances to6 on edges and5 on nonedges, and keep guard-distance3 and gap1. Its literal shifted cost saves exactly one per cut edge. This proves unweighted hardness under the same adjacency restriction, using a growing alphabet and an input metric.

The three-letter result uses independently supplied SP pair weights. The unweighted result has an alphabet and substitution matrix that grow with the graph. Neither establishes hardness for unweighted one-column alignment under a fixed DNA/protein alphabet and fixed score matrix. Both residue matrices are metrics, but their gap costs violate the triangle inequality through the gap symbol; that stronger metric condition yields the easy case above.

The one-column construction permits adjacent opposite-profile gaps (`HV` and `VH`); the guarded two-column construction explicitly forbids them. Original MUSEQAL defaults were not established from the unavailable full article, so no statement about that exact program configuration is made.

## Artifacts

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Literature and novelty audit](RESEARCH.md).
- [Paper–Lean mapping](docs/paper-lean-map.json).
- [Lean proof library](lean/BestSplitCuts), with pinned Lean/Mathlib metadata.
- [Independent Palomar Challenge and Solution](lean/palomar/BestSplitCuts).
- [Submission preparation](PALOMAR.md), deterministic `submission.zip`, and content manifest.

Every numbered manuscript result has a full matching Lean statement. The formalization proves the literal three-path enumeration, cost identities, exact reductions, and tractable boundaries. It does not formalize Turing-machine complexity classes or re-prove the cited NP-completeness of Simple Max-Cut. The additional count-vector formula and algorithm are stated explicitly as outside the Lean targets.

**Status:** source-reviewed proof drafts; **no Lean compilation, kernel checking, Comparator/NanoDa run, or external Palomar submission has been performed**. Proof-library and Solution source contain no admissions or custom axioms. Challenge placeholders are intentional. Human line-by-line review and specialist publication-priority review remain outstanding.

## Run the exact prototype

All arithmetic uses Python's standard-library `fractions.Fraction` or integers.

```sh
python3 checks/solve.py
python3 checks/solve.py --guarded
python3 checks/solve.py --unweighted-guard
python3 checks/solve.py checks/binary-example.json --binary
python3 checks/solve.py checks/counts-example.json --counts
python3 checks/verify.py
python3 lean/scripts/sync_interfaces.py --check
```

The default example reduces a triangle to nine singleton rows: initial cost27, improvement8, optimum19. `--guarded` gives nine length-two rows with initial cost54 and optimum46, respecting the adjacency restriction. The general solver exhaustively enumerates proper splits, so its running time is exponential. `--binary` uses the proved two-letter rule. `--counts` requires unweighted SP, enumerates residue-count vectors, and constructs an attaining representative split; it is not a Lean-refined implementation.

Input JSON contains `labels`, `alphabet`, a symmetric `substitution` matrix, `gap`, and optionally `pair_weights` in lexicographic unordered row-pair order. Omitted weights are all one. Use integers or rational strings such as `"1/2"`; floating-point input is rejected.

Recorded checks include 208 literal split calculations, 125,496 subdivision cuts across 71 nonempty graphs, 1,096 weighted binary instances, 1,098 unweighted metric graphs, 132,328 triangle checks, and 1,089 count-vector comparisons with literal exhaustive search. The guard-specific checks cover all 108 letter/side/path cases, all 64 metric triangles, 71 graph reductions and 8 complete guarded split searches. The unweighted guarded checks cover 74 graphs and 1,422 literal path costs. Finite checks support the implementation; the general reductions use the symbolic proofs.

## Credit and scope

The user directed the work; OpenAI ChatGPT agents prepared the draft and artifacts. Max-Cut hardness, the subdivision argument, and general profile-alignment hardness are credited as existing methods. The proposed contribution is the precise split-selection characterization and alphabet boundary. The result does not prove faster iterative convergence, better final objective values, biological accuracy, or practical performance for long profiles.
