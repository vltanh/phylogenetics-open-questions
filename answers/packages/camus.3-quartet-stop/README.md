# A confidence rule for the CAMUS reticulation budget

On a correct base under a positive displayed-tree coalescent mixture, simultaneous quartet tests give a lower confidence bound for the reticulation count. For a true count $k_0$, exact recovery follows on the confidence event if $k_0$ strong tested witnesses have pairwise disjoint candidate sets. An exact comparison on separated clades quantifies the cost of conservative testing and the loss of power of a fixed relative cutoff. On a caterpillar with distinct unit-weight quartets, the best score under an upper budget is $0,2,2,3$ for budgets zero through three and stays at three thereafter.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Question](../../../questions/camus.3.json) · [Sources](docs/SOURCES.md)

## Scope

Partial answer for the count and displayed evidence on a prespecified family of leaf sets. The general network coalescent, localization of the hybrid edges, an incorrect base and comparative accuracy on empirical networks remain outside the guarantee.

## Checks and proof map

Run `python3 -B checks/verify.py` for the finite examples, path enumeration and signature checks. Run `python3 -B checks/power.py` to reproduce the table of count recovery probabilities with exact arithmetic. See the [sources and experiment](docs/SOURCES.md). The [standalone Lean archive](camus-stop-palomar.zip) and [checksum](camus-stop-palomar.zip.sha256) contain the sources used for local verification.

In `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [Challenge](lean/palomar/CamusQuartetStop/Challenge.lean) contains comparison statements with proof placeholders. The [Solution](lean/palomar/CamusQuartetStop/Solution.lean) imports [Main](lean/CamusQuartetStop/Main.lean) independently. The audit checks the library and Solution. The [Comparator configuration](lean/palomar/CamusQuartetStop/comparator.json) specifies the targets.

Lean proves the mixture excess, simultaneous error bound for independent loci, budget confidence statement, witness separation, caterpillar scores, effective stem identity and randomized testing limit. It checks the local mixture, separated budget and product formula for the graft comparison. The manuscript supplies the coalescent interpretation, network and pruning arguments, reduction to local labels, their independence and consistency corollary. The trinomial table is checked externally.

[Defs](lean/CamusQuartetStop/Defs.lean) models gains by sets. The empty choice of edges is compatible. The budget counts additions and `scoreAt` takes a union of gains under an upper budget. The interpretation by exact-count columns uses CAMUS Lemma 1. The cover infimum is infinite if the certified set cannot be covered.

[Inference](lean/CamusQuartetStop/Inference.lean) represents leaf sets by `A` and resolutions by labels 0, 1 and 2. In `confidence` the set `outside` lists tested resolutions absent from the constraint tree. `F` is a compatible cover of the population target. The event `bracket` gives the witness lower bound, the comparison of observed, population and true budgets, and the score criterion for every upper budget. The gap bias assumption applies separately at each locus.

The caterpillar uses indices 0 through 7 for the leaves and 8 through 14 for the internal spine in ascending order. Index 15 represents the inserted donor vertex in the switched tree. Repeated parent traversal covers each full path because the switched parent map on a legal pair is acyclic. An ancestral donor starts the cycle at its child endpoint. [Paths](lean/CamusQuartetStop/Paths.lean) checks the finite cases by kernel reduction.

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
