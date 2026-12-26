# When to stop adding reticulations in CAMUS

Simultaneous quartet tests give a lower confidence bound on the reticulation count for a correct CAMUS base in a displayed-tree coalescent mixture. A cumulative product test allows repeated checks after each locus. In paired simulations with multiple reticulations the stopping rules reduce overestimation but can miss weak signals. The budget scores $0,2,2,3$ occur even with feasible evidence, so stopping at the first equality can miss a necessary edge.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Question](../../../questions/camus.3.json) · [Sources](docs/SOURCES.md)

## Scope

The experiment compares inferred counts, displayed quartets and softwired clusters on complete gene trees simulated under a known base. The fixed-sample rule recovers the count given sufficiently strong witnesses with disjoint supports. The repeated-check rule controls overestimation for independent identically distributed loci. Exact display recovery can leave edge direction ambiguous. Independent lineage switches can invalidate the population criterion.

## Checks and proof map

Run `python3 -B checks/verify.py` for the finite examples, path enumeration and signature checks. Run `python3 -B checks/power.py` to reproduce the table of count recovery probabilities with exact arithmetic. See the [sources and experiment](docs/SOURCES.md). The [standalone Lean archive](camus-stop-palomar.zip) and [checksum](camus-stop-palomar.zip.sha256) contain the sources used for local verification. Run `python3 -B checks/networks.py` and `python3 -B checks/run_camus.py` for the full-network experiments. Run `python3 -B checks/package.py` with PyYAML for the archive and interface checks.

In `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [Challenge](lean/palomar/CamusQuartetStop/Challenge.lean) contains comparison statements with proof placeholders. The [Solution](lean/palomar/CamusQuartetStop/Solution.lean) imports [Main](lean/CamusQuartetStop/Main.lean) independently. The audit checks the library and Solution. The [Comparator configuration](lean/palomar/CamusQuartetStop/comparator.json) specifies the targets. Use `python3 -B checks/comparator.py` in the package root with the pinned toolchain and Comparator installed for a replay.

Lean proves the excess identity, coupling and fixed-sample bounds, the budget guarantee, the finite-horizon product test, the separated count reduction, feasible and infeasible plateaus, triangle calculations and testing limits. The graph and coalescent interpretations, infinite-horizon and consistency arguments, trinomial evaluation, simulations and software comparison are outside Lean.

[Defs](lean/CamusQuartetStop/Defs.lean) models gains by sets. The empty choice of edges is compatible. The budget counts additions and `scoreAt` takes a union of gains under an upper budget. The interpretation by exact-count columns uses CAMUS Lemma 1. The cover infimum is infinite if the certified set cannot be covered.

[Inference](lean/CamusQuartetStop/Inference.lean) represents leaf sets by `A` and resolutions by labels 0, 1 and 2. In `confidence` the set `outside` lists tested resolutions absent from the constraint tree. `F` is a compatible cover of the population target. The event `bracket` gives the witness lower bound, the comparison of observed, population and true budgets, and the score criterion for every upper budget. The gap bias assumption applies separately at each locus.

The caterpillar uses indices 0 through 7 for the leaves and 8 through 14 for the internal spine in ascending order. Index 15 represents the inserted donor vertex in the switched tree. Repeated parent traversal covers each full path because the switched parent map on a legal pair is acyclic. An ancestral donor starts the cycle at its child endpoint. [Paths](lean/CamusQuartetStop/Paths.lean) checks the finite cases by kernel reduction.

[MonitoringDefs](lean/CamusQuartetStop/MonitoringDefs.lean) defines crossing by a product at any prefix, including the empty prefix. In `sequentialBudget`, a report may select any subset of the cumulative evidence. The hypothesis `hnull` requires a nonpositive expected gap against each competitor for every absent tested label. [FeasibleDefs](lean/CamusQuartetStop/FeasibleDefs.lean) gives the coverable family of targets on the same caterpillar.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `msc_excess` | [Mixture](lean/CamusQuartetStop/Mixture.lean) | Section 2, excess identity |
| `hidden_gall` | [Mixture](lean/CamusQuartetStop/Mixture.lean) | Section 6, triangle stem mixture |
| `simultaneous_filter` | [Sample](lean/CamusQuartetStop/Sample.lean) | Section 2, simultaneous filtering |
| `lower_bound_and_saturation` | [Cover](lean/CamusQuartetStop/Cover.lean) | Section 3, stopping and witnesses |
| `packing_lower_bound` | [Cover](lean/CamusQuartetStop/Cover.lean) | Section 3, stopping and witnesses |
| `clade_witness_separation` | [Cover](lean/CamusQuartetStop/Cover.lean) | Section 3, stopping and witnesses |
| `productiveFacts` | [Paths](lean/CamusQuartetStop/Paths.lean) | Section 5, cycle paths and attaining families |
| `productiveTriple` | [Paths](lean/CamusQuartetStop/Paths.lean) | Section 5, cycle paths and attaining families |
| `productiveDouble` | [Paths](lean/CamusQuartetStop/Paths.lean) | Section 5, cycle paths and attaining families |
| `pathLimit` | [Plateau](lean/CamusQuartetStop/Plateau.lean) | Section 5, optimum scores for upper budgets |
| `plateauLimit` | [Plateau](lean/CamusQuartetStop/Plateau.lean) | Section 5, optimum scores for upper budgets |
| `caterpillar_plateau` | [Plateau](lean/CamusQuartetStop/Plateau.lean) | Section 5, optimum scores for upper budgets |
| `overlap` | [Distance](lean/CamusQuartetStop/Distance.lean) | Section 6, total variation and testing |
| `normalized` | [Distance](lean/CamusQuartetStop/Distance.lean) | Section 6, total variation and testing |
| `productsTV` | [Distance](lean/CamusQuartetStop/Distance.lean) | Section 6, total variation and testing |
| `weightedTV` | [Distance](lean/CamusQuartetStop/Distance.lean) | Section 6, total variation and testing |
| `rare_reticulation` | [Distance](lean/CamusQuartetStop/Distance.lean) | Section 6, total variation and testing |
| `testLimit` | [Distance](lean/CamusQuartetStop/Distance.lean) | Section 6, total variation and testing |
| `localBudget` | [Grafts](lean/CamusQuartetStop/Grafts.lean) | Section 4, separated clades |
| `allSites` | [Grafts](lean/CamusQuartetStop/Grafts.lean) | Section 4, separated clades |
| `graftLaw` | [Grafts](lean/CamusQuartetStop/Grafts.lean) | Section 4, separated clades |
| `radiusLevel` | [Main](lean/CamusQuartetStop/Main.lean) | Sections 2 and 3, confidence bound |
| `confidence` | [Main](lean/CamusQuartetStop/Main.lean) | Sections 2 and 3, confidence bound |
| `crossingBound` | [Monitoring](lean/CamusQuartetStop/Monitoring.lean) | Section 3.1, finite-horizon maximal inequality |
| `factorMean` | [Monitoring](lean/CamusQuartetStop/Monitoring.lean) | Section 3.1, comparison factor |
| `sequentialBudget` | [Monitoring](lean/CamusQuartetStop/Monitoring.lean) | Section 3.1, selected reports and overestimation |
| `prefixFactor` | [Alignment](lean/CamusQuartetStop/Alignment.lean) | Section 3.1, product from counts |
| `coupledBias` | [Alignment](lean/CamusQuartetStop/Alignment.lean) | Section 2, observation error |
| `completeFilter` | [Alignment](lean/CamusQuartetStop/Alignment.lean) | Section 3, equality on strong evidence |
| `feasibleCover` | [Feasible](lean/CamusQuartetStop/Feasible.lean) | Section 5.1, compatible cover |
| `feasiblePlateau` | [Feasible](lean/CamusQuartetStop/Feasible.lean) | Section 5.1, plateau with minimum budget three |
| `independentTriangle` | [Alignment](lean/CamusQuartetStop/Alignment.lean) | Section 6, independent lineage switches |
