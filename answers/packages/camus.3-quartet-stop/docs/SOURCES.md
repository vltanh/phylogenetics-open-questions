# Source and prior-work audit

- Willson and Warnow, [CAMUS](https://doi.org/10.1093/bioinformatics/btag245). Definition 1 fixes the sense of a rooted level-1 base extension. Lemma 1 assigns each non-base displayed quartet to a unique selected singleton addition. Section 2.4 describes exact-count columns and stopping on an unchanged optimum. Taking a running maximum gives the score under an upper budget. Section 3.4, Algorithm 1 retains the top empirical quartet and uses a relative gap for the runner-up. Section 6, p. 11 asks for a statistical stopping procedure and empirical accuracy beyond one reticulation.
- Gerard, Gibbs and Kubatko, [Estimating hybridization in the presence of coalescence using phylogenetic intraspecific sampling](https://doi.org/10.1186/1471-2148-11-291), gives the shared parent-choice model. Allman et al. describe the corresponding product distribution on displayed trees in their [identifiability study](https://doi.org/10.1007/s11538-024-01339-4), p. 14. Allman, Degnan and Rhodes, [Identifying the rooted species tree from the distribution of unrooted gene trees under the coalescent](https://doi.org/10.1007/s00285-010-0355-7), §4.1 supplies the conditional quartet probabilities.
- Allman, Baños and Rhodes, [NANUQ](https://doi.org/10.1186/s13015-019-0159-2), “Testing empirical quartet counts” and Theorem 36 give quartet tests and consistency for a different distance reconstruction procedure, under numerical hypotheses for induced three-cycles. Allman et al., [NANUQ+](https://doi.org/10.1186/s13015-025-00274-w), Definition 3.1 gives the reduced tree-or-single-four-cycle configurations. The draft uses the displayed-tree mixture identity for a certified display filter. It leaves the full NMSC outside that guarantee.
- Allman, Baños, Garrote-López and Rhodes, [Identifiability of Level-1 Species Networks from Gene Tree Quartets](https://doi.org/10.1007/s11538-024-01339-4), Proposition 6(1) and its proof give exact contraction of a triangle on a sister pair with the hybrid leading to one of the leaves. The full topological gene tree law is preserved. Equation (1) in the proof of part (2) gives the conditional concordance factors for independent switches at a hybrid with two descendant leaves. The explicit survival calculation and disjoint composition in this package apply that obstruction to inference of the count.
- Solís-Lemus and Ané, [SNaQ](https://doi.org/10.1371/journal.pgen.1005896), Discussion, “Uncertainty in the number of hybridizations,” uses a slope heuristic and proposes extending a quartet goodness-of-fit test to test adequacy of a candidate budget. That proposal supplies neither the fixed-base cover rule nor its simultaneous error guarantee.
- The [CATNIP inference reference](https://github.com/vltanh/CATNIP/blob/7cd58d4be03dd1032849b9d545c5e682051b755a/docs/inference.md) describes learned filtering, weighting and iterative guide refinement.
- The [CAMUS formalization](https://github.com/formal-phylogenetics/lean4-camus/tree/343e4799392e75bf2b54cf2c6b1cb6944ca06b1e/Camus/Restriction) gives counterexamples to exact-count monotonicity and stopping on the first plateau. Its stopping example uses a repeated quartet. Section 5 of this manuscript uses distinct unit-weight quartets. The [cycle definition](https://github.com/formal-phylogenetics/lean4-camus/blob/343e4799392e75bf2b54cf2c6b1cb6944ca06b1e/Camus/Defs.lean#L215-L223) includes an ancestral donor child and excludes its parent.

## Controlled accuracy calculation

[power.py](../checks/power.py) sums the trinomial probabilities with integer weights. The column order is inheritance probability, locus sample size, integer threshold, confidence-rule count recovery, exact alternate-label selection, default-filter count recovery and confidence-rule error. The first-line tie preference in Algorithm 1 is fixed to the base in this experiment. The default filter uses its published threshold of 0.5. Its stopping convention here is the smallest maximizing budget.

The tested family is fixed before sampling. The calculation concerns the reticulation count on separated grafts with one sampled lineage per species. It does not estimate empirical accuracy of an implementation on real data.

## Repeated testing and simulated networks

The cumulative product rule uses the maximal inequality of Ville. See [Howard et al.](https://arxiv.org/abs/1808.03204) on time-uniform bounds. The [BROOQS preprint](https://doi.org/10.64898/2026.08.31.748319) describes overestimation by CAMUS in a different design.

Use Python 3.14 with assertions enabled. From the package root run the following commands.

```sh
python3 -B checks/verify.py
python3 -B checks/power.py
python3 -B checks/networks.py
python3 -B checks/run_camus.py
```

The [network checker](../checks/networks.py) simulates complete gene trees under the coalescent on the displayed trees in Section 4.1. It uses seeds starting at 14750000 in order of the tree control, then the grid of true counts and inheritance probabilities in the table, with replicate varying fastest. Locus prefixes share their gene trees. For each compatible family, switching the indicated arcs toward the donor verifies the predicted quartets and clades. Since every subset occurs, the check includes every choice of incoming edges. Ties among covers use minimum displayed surplus followed by lexicographic edge order. In [the recorded fits](../checks/fits.csv), `fifths` gives the numerator of the inheritance probability over five. The `false` field counts retained non-base resolutions absent from the generating displays. Edge codes use decimal donor and recipient masks with bit zero for A and bit eleven for L.

The [CAMUS checker](../checks/run_camus.py) resolves all incoming-edge choices in the [recorded software output](../checks/camus.csv) to compute the union of displayed quartets and softwired clusters. For the executable replay use [CAMUS v1.0.2](https://github.com/jsdoublel/camus/releases/tag/v1.0.2), Linux amd64 SHA-256 `9fd8d6b2a1e1a65775498c95021bdcfff5a31ae66bc28b6bb73c91dd7f269645`. Supply an unused working directory on disk.

```sh
python3 -B checks/run_camus.py --camus /path/to/camus --work /path/to/fresh/directory
```

The recorded run used Python 3.14.10 and `-n 1 -q 2 -t 0.5` with the default stopping path. The replay requires exact equality of extended Newick strings. Different choices among optimal tied edges can change these strings and the error totals. The summary fields are true count, inheritance numerator, sample size, then for each method the frequencies of correct counts, overestimation, exact quartet recovery and exact softwired recovery, followed by total softwired cluster loss. The exhaustive default-filter fit in `fits.csv` is a comparison with deterministic ties. Column D of the paper uses the executable output in `camus.csv`.
