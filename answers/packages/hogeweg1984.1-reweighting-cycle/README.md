# Cycling without a stable guide in progressive alignment

With unweighted identity scores, global alignment and untransformed group averages, five sequences give a strict two-cycle in which only one row changes gap position. No rooted binary guide reproduces its unrooted topology, even allowing all ties. The result covers opening cost five with zero extension and a neighborhood of those penalties. With optional mutation weights a separate example cycles without any gaps.

[Question](../../../questions/hogeweg1984.1.json) · [Hogeweg and Hesper](https://doi.org/10.1007/BF02257378) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex)

## Reproduction

Run `python3 checks/unweighted.py` for the unweighted witness. It scores every possible first pair or gap run by suffix dynamic programming, follows all maximizing choices, and enumerates rooted guides by bipartition. The test uses the opening and extension charges `(5, 0)`. Section 2 of the paper extends the result to the stated range by strict inequalities.

Run `python3 checks/verify.py` for the mutation weights and compare the output with [the exact results](checks/results.json). It roots each unrooted topology on the edge incident to H and explores all minimum-distance merges compatible with its splits. Section 3 excludes stable guides by bounding completions of merge prefixes.

From `lean/` run `lake build` followed by `lake env lean scripts/Audit.lean`. The audit checks the solution separately from the statement templates. The [comparator](lean/palomar/HogewegCycle/comparator.json) lists the public theorems. The [standalone archive](palomar-source.zip) includes these sources, the manuscript and the independent checks. Run `python3 checks/package.py --check` from the package root to check the archive and its [checksum](palomar-source.zip.sha256).

## Proof map

Lean tests the alignment bounds, all optimal restricted gap choices, strict group-average margins and split differences on the generated rooted guides. It proves the penalty inequalities. For mutation weights it proves the separator lemma, checks the initialized cycle and excludes even a relaxed merge prefix using independent intervals for site weights. The paper justifies the skip recurrence, guide enumeration and correspondence of masks, merge histories and Fitch completions with tree operations. The Python checks are independent.

The [definitions](lean/HogewegCycle/Defs.lean) and [rules](lean/HogewegCycle/Rules.lean) encode weighted merge prefixes. The [profile comparisons](lean/HogewegCycle/Progressive.lean) and [guide updates](lean/HogewegCycle/Updates.lean) encode the unweighted iteration. The public names below belong to `HogewegCycleChallenge`.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `rankBound` | [Guard](lean/HogewegCycle/Guard.lean) | Section 3, diagonal matching |
| `window` | [Guard](lean/HogewegCycle/Guard.lean) | Section 3, diagonal matching |
| `guard_forces_alignment` | [Guard](lean/HogewegCycle/Guard.lean) | Section 3, diagonal matching |
| `lower` | [Prune](lean/HogewegCycle/Prune.lean) | Section 3, interval pruning |
| `upper` | [Prune](lean/HogewegCycle/Prune.lean) | Section 3, interval pruning |
| `localBound` | [Prune](lean/HogewegCycle/Prune.lean) | Section 3, interval pruning |
| `totalBound` | [Prune](lean/HogewegCycle/Prune.lean) | Section 3, interval pruning |
| `keep` | [Prune](lean/HogewegCycle/Prune.lean) | Section 3, interval pruning |
| `keepRun` | [Prune](lean/HogewegCycle/Prune.lean) | Section 3, interval pruning |
| `strict_two_cycle` | [Weighted](lean/HogewegCycle/Weighted.lean) | Section 3, weighted traces and pruning |
| `blocks` | [Weighted](lean/HogewegCycle/Weighted.lean) | Section 3, weighted traces and pruning |
| `allOptimal` | [Checked](lean/HogewegCycle/Checked.lean) | Section 2, alignment bounds |
| `no_unrooted_fixed_point` | [Main](lean/HogewegCycle/Main.lean) | Section 3, no admissible weighted prefix |
| `distinctSplits` | [Main](lean/HogewegCycle/Main.lean) | Section 3, incompatible weighted splits |
| `table` | [Main](lean/HogewegCycle/Main.lean) | Section 2, unweighted outcomes |
| `mismatch` | [Main](lean/HogewegCycle/Main.lean) | Section 2, unweighted outcomes |
| `unweighted` | [Main](lean/HogewegCycle/Main.lean) | Section 2, unweighted outcomes |
| `noUnweighted` | [Main](lean/HogewegCycle/Main.lean) | Section 2, unweighted outcomes |
| `gapMargin` | [Main](lean/HogewegCycle/Main.lean) | Section 2, gap penalty range |
| `scoreMargin` | [Main](lean/HogewegCycle/Main.lean) | Section 2, cluster margin |
