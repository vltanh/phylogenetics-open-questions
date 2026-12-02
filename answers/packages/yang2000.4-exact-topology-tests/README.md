# Exact finite-sample likelihood tests for Yang's clock triple

Question [yang2000.4](../../../questions/yang2000.4.json) asks how to assess significance after selecting an ML tree in Yang's three-species stationary symmetric binary clock model. The [draft paper](docs/paper.pdf) gives a finite-sample test of the star and each of the three resolved labels using Yang's full likelihood with branch lengths profiled in every model. Conditions include a fixed labeled three-taxon set and iid sites. A hypothesized cherry includes the unresolved boundary. The confidence set covers the true label with probability at least $1-\alpha$ at every fixed sample size. Declaring a unique resolved label from the set controls the probability of a false resolution under both star and resolved laws.

Conditional on the nonconstant count, the star has uniform cherry labels. A monotone coupling proves that the star is also least favorable for the whole profile likelihood-ratio tail under any specified cherry. This yields a sharp conditional p-value even with unspecified divergence times. The arithmetic scan visits $O(m+1)$ rows and thresholds for $m$ nonconstant sites, after precomputing the rational profiles. Integer sizes grow with the input. The confidence set is pointwise consistent at every identifiable resolved law in the probability closure.

## Exact replay

From this directory with Python 3.10 or later:

```sh
python3 checks/exact_topology.py 762 54 41 38
PYTHONDONTWRITEBYTECODE=1 python3 checks/verify.py
sha256sum -c palomar-source.zip.sha256
```

The counts in Yang's Table 1 give p-values about 0.1423027357, 1, 0.0905457852 and 0.0905457852 for the star and cherries 12, 23 and 31. The confidence set at 5% retains all four. Replay checks compare the rational triangle profiles to explicit grid points, compare the scan with independent multinomial enumeration, and check conditional test size and domination exactly. Counts and rounded decimals are in [results.json](checks/results.json).

## Sources and scope

Yang's §2, Eq. (15) and Tables 1–3 supply the binary clock and analytical likelihoods. Newton's bootstrap in a symmetric three-taxon model, Yang and Rannala's Bayesian analysis with the same sequence likelihood, and Mitchell, Allman and Rhodes's boundary approximations on coalescent trinomial data address related inference questions. Sayyari and Mirarab use a Pearson test on coalescent quartet frequencies. The present calculation conditions the sequence counts but keeps the full branch-length-profiled sequence statistic. It provides an exact least favorable tail for each named cherry and accounts for choosing the best resolution within the test. [Yang, 2000](https://doi.org/10.1098/rspb.2000.0974) [Newton, 1996, §4](https://doi.org/10.1093/biomet/83.2.315) [Yang and Rannala, 2005, Eq. (3)](https://doi.org/10.1080/10635150590945313) [Mitchell et al., 2019, Example 2.3 and §§4–5](https://doi.org/10.1214/19-EJS1576) [Sayyari and Mirarab, 2018, §2.1](https://doi.org/10.3390/genes9030132)

The prior PR audit found no direct answer for this question ID. [PR #448](https://github.com/vltanh/phylogenetics-open-questions/pull/448) works with chronologically first interspecific coalescences for unequal sampling and uses a different conditional statistic. [PR #1016](https://github.com/vltanh/phylogenetics-open-questions/pull/1016) documents the dimension of Yang's model. The paper and checks here concern the significance question.

## Lean and Palomar package

The [definitions](lean/YangExactTriples/Defs.lean) specify the probability chart, analytic profiles, finite weighted word sums, rejection event, and row counts. [Main](lean/YangExactTriples/Main.lean) has twelve theorem statements and twelve unfinished proofs. It includes a deterministic formulation of the consistency result along frequency paths, which the paper applies to iid samples. The paper proves the arithmetic operation bound. The recurrence and exact row formula are the Lean targets for the scan, with the executable refinements and operation counts in the manuscript and Python checks. Lean and Comparator compilation were deferred.

The standalone [Palomar source archive](palomar-source.zip) pins Lean 4.37.0-rc1 and its Mathlib revision. Its Challenge and Solution module declarations match those in the catalogue formalization.

Ziheng Yang formulated the problem and gave the original likelihood and data. The-Anh Vu-Le directed the research. OpenAI Codex developed the proofs and reference implementation and drafted the Lean statements.
