# Estimating level-1 networks from sparse and corrupted splits

For incomplete binary split coverage, an exact estimator returns a minimum-reticulation level-1 topology and the features shared by all feasible fits. Missing entries and arbitrary corruption in a bounded number of groups are allowed. A property is forced after every perturbation of at most $b$ groups at fitting budget $b$ exactly when it holds for every fit at budget $2b$ on the unperturbed data. A labelled sunlet on $n\ge 6$ taxa, including its hybrid, admits a sharp defining panel of $(n-2)(2b+1)$ complete columns under $b$ column errors.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Question](../../../questions/warnow2025.2.json) · [Sources](RESEARCH.md)

## Scope

The estimator allows incomplete split coverage, masked characters and falsely retained homoplastic columns. It returns a feasible topology when the budget suffices and reports ambiguity over all fits. A prescribed lower cycle length includes the source setting of five. Identification requires separation from rivals. The sharp panel size is for a chosen sunlet and an informative design. The unrestricted search can take exponential time.

## Estimation

Run `python3 -B estimate.py example.json` or add `--all` to see the feasible fits. The input has a taxon count `n` and a list `calls` of strings in taxon order over `0`, `1` and `?`. Taxon indices start at zero. A call is one column. The optional `girth` defaults to five. Set `groups` to `columns` (the default), `cells` or a rectangular array of nonnegative integer labels aligned with the calls. Entries with the same label cost one unit together. Supply a nonnegative integer `budget` or omit it to minimize the error count first.

The output gives the minimum error count. For a feasible budget it gives an estimate, a charged set, completed columns and features shared by all fits. Each cycle starts at its hybrid and lists its incident taxon blocks up to reversal. Bridge and displayed split lists omit pendant splits and report one side per split. The estimate breaks ties by error count and then by a fixed ordering of the encodings. The exact search is intended for small taxon sets.

## Checks and proof map

Run `python3 -B checks/verify.py` to compare the estimator with independent Prüfer enumeration, explicit switching and exhaustive repair. The [archive](submission.zip), [checksum](submission.zip.sha256) and [manifest](MANIFEST.sha256) identify the source package.

In `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [Challenge](lean/palomar/SparseSplits/Challenge.lean) contains comparison statements with proof placeholders. The [Solution](lean/palomar/SparseSplits/Solution.lean) imports [Main](lean/SparseSplits/Main.lean) independently. The audit checks the library and Solution. The [Comparator configuration](lean/palomar/SparseSplits/comparator.json) specifies the targets.

Lean proves the graph counting bound from explicit gall witnesses, switching and single-change equivalence, group repair and search, adversarial recovery and ambiguity, a probability bound for independent masked calls, and the sharp sunlet design under explicit split profile and rival hypotheses. The paper derives the graph encoding, proves the skeleton and layout implications, and applies Gusfield’s algorithm in a separate special case. Verification excludes the Python implementation.

[Graph](lean/SparseSplits/Graph.lean) specifies binary graphs and switching. [Model](lean/SparseSplits/Model.lean) defines grouped errors and feasible networks. [Ring](lean/SparseSplits/Ring.lean) and [Separator](lean/SparseSplits/Separator.lean) specify marked orders and the bridge condition.

[Formal scope](docs/REPORT.md) · [Credits](docs/CREDITS.md)

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `count_bound` | [Bound](lean/SparseSplits/Bound.lean) | Theorem 1, cycle counting |
| `search_spec` | [Cover](lean/SparseSplits/Cover.lean) | Theorem 2, inclusion-minimal unions |
| `incompatible` | [Cut](lean/SparseSplits/Cut.lean) | Theorem 4, exclusion of bridges |
| `rigidity` | [Design](lean/SparseSplits/Design.lean) | Theorem 4, rigidity and repeated calls |
| `design` | [Design](lean/SparseSplits/Design.lean) | Theorem 4, rigidity and repeated calls |
| `lower` | [Design](lean/SparseSplits/Design.lean) | Theorem 4, lower bound allowing trivial splits |
| `pair_positions` | [Ends](lean/SparseSplits/Ends.lean) | Theorem 4, pair positions and anchors |
| `anchor_order` | [Ends](lean/SparseSplits/Ends.lean) | Theorem 4, pair positions and anchors |
| `certificateFacts` | [Facts](lean/SparseSplits/Facts.lean) | Theorem 4, size, separation and crossing |
| `substantial` | [Interior](lean/SparseSplits/Interior.lean) | Theorem 4, nontriviality |
| `column_spec` | [Local](lean/SparseSplits/Local.lean) | Theorem 2, separate column and cell loss |
| `cell_spec` | [Local](lean/SparseSplits/Local.lean) | Theorem 2, separate column and cell loss |
| `sparseRecovery` | [Main](lean/SparseSplits/Main.lean) | Theorem 4, graph applications under profile and rival hypotheses |
| `necessaryRecovery` | [Main](lean/SparseSplits/Main.lean) | Theorem 4, graph applications under profile and rival hypotheses |
| `needed` | [Needed](lean/SparseSplits/Needed.lean) | Theorem 4, adjacent swaps |
| `exists_pick` | [Realize](lean/SparseSplits/Realize.lean) | Theorem 1, switching and pendant splits |
| `split_iff_mutation` | [Realize](lean/SparseSplits/Realize.lean) | Theorem 1, switching and pendant splits |
| `shows_pendant` | [Realize](lean/SparseSplits/Realize.lean) | Theorem 1, switching and pendant splits |
| `coverage` | [Recovery](lean/SparseSplits/Recovery.lean) | Theorem 2, coverage of the truth |
| `robustRecovery` | [Recovery](lean/SparseSplits/Recovery.lean) | Theorem 5, perturbations of independent calls |
| `enumerated` | [Repair](lean/SparseSplits/Repair.lean) | Theorem 1, enumeration |
| `mutationPanel` | [Repair](lean/SparseSplits/Repair.lean) | Theorem 1, individual column switchings |
| `repairSpec` | [Repair](lean/SparseSplits/Repair.lean) | Theorem 2, feasibility and repair |
| `bestSpec` | [Repair](lean/SparseSplits/Repair.lean) | Theorem 2, feasibility and repair |
| `reachSpec` | [Robust](lean/SparseSplits/Robust.lean) | Theorem 3, perturbation and interpolation |
| `radiusSpec` | [Robust](lean/SparseSplits/Robust.lean) | Theorem 3, perturbation and interpolation |
| `ambiguity` | [Robust](lean/SparseSplits/Robust.lean) | Theorem 3, perturbation and interpolation |
| `sunlet` | [Sunlet](lean/SparseSplits/Sunlet.lean) | Theorem 4, identification up to reflection |
| `witnessTail` | [Witness](lean/SparseSplits/Witness.lean) | Theorem 5, incompatible columns |
