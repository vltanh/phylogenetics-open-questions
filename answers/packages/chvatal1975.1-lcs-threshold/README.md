# A finite witness length for the binary LCS threshold and a test using feasible subsequences

Frazier’s width 24 certificate gives $c_2 \ge 859206978/2^{30}>4/5$. Using its potential range and a comparison of disjoint prefix and suffix scores, the draft obtains $\mu_n/n>0.800001$ for every $n\ge335544320$ and $\mu_n/n>0.80005$ at $n=2^{30}$. These conclusions use an external integer check. Separately, a one-sided test for any score bounded by the normalized optimum has error at most $\exp(-2n^2mt^2/(2n-1))$ for a margin $t\ge0$ on $m$ independent pairs of fair binary words of length $n>0$. The archived sample gives a lower confidence endpoint of $52842231/65536000$.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Question](../../../questions/chvatal1975.1.json) · [Claim scope](../../../relationships/chvatal1975.1--answer--chvatal1975.1-lcs-threshold.json)

## Deterministic lower bound

The [preprint by Zachary Frazier](https://hexagonmath.org/pdf/2612.00653v1) proves the limiting lower bound by a dynamic program on the boundary of the prefix table. The [certificate](https://doi.org/10.5281/zenodo.24492459) stores a potential on the states of this program. Theorem 3 of the draft gives an explicit finite consequence. It uses the potential range, a comparison with the suffixes in reverse order and an estimate for nearby splits.

For the full integer check, download `w24.ecert` from the dataset and supply its path as `CERT`. The file occupies about 27.35 GiB. The checker uses a read-only mapping and performs random reads throughout the file. Use a little-endian Linux machine with enough memory for the file and lookup tables. From the package root with a C++20 compiler supporting OpenMP and Python 3.10 or later, run

```sh
g++ -std=c++20 -O3 -march=native -fopenmp checks/verify24.cpp -o verify24
python3 -B checks/witness.py --checker ./verify24 --certificate "$CERT"
```

[The driver](checks/witness.py) checks the SHA-256 published in Appendix D before opening the data in the [verifier](checks/verify24.cpp). The program builds the lookup index from the key stream, uses a bit-string update checked against scalar rows and evaluates forced steps by recursive averaging. It tests all initial states and verifies every stored inequality at $R=429603489$, $S=2^{30}$. [Frazier’s checker](https://github.com/zfrzr/chvatal-sankoff/blob/corner-automata-2026/scripts/corner_automaton/checker/corner_checker.cpp) uses scalar updates and weighted sums over the leaves. Running the driver without the archive checks only the finite estimates and short-word examples, plus the mask and row tests when a checker is supplied.

## Statistical evidence

[Plan](checks/sample-plan.json) · [Captured bytes](checks/sample.bin) · [Score list](checks/sample-results.json)

The statistical interpretation assumes a fixed design and independent fair input bits. The [Python replay](checks/replay.py) uses bit-string rows. The [scalar replay](checks/scalar-replay.cpp) computes all full scores independently. The record gives positive exponents $b$ for error bounds $\exp(-b)$, both with and without complement symmetry. The deterministic argument does not use this sample.

```sh
python3 -B checks/replay.py
g++ -std=c++17 -O3 checks/scalar-replay.cpp -o scalar
python3 -B checks/witness.py --scalar ./scalar
```

## Proof map

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The [Challenge](lean/palomar/LCSThreshold/Challenge.lean) provides the independent statements. The audit checks the library and [Solution](lean/palomar/LCSThreshold/Solution.lean). The [standalone source archive](palomar-source.zip) and [checksum](palomar-source.zip.sha256) include code and sample data. The external certificate stays on Zenodo.

Lean proves the LCS sensitivity, limit and finite witness criterion, the exponential moment and confidence bounds, and the reflected prefix and grid estimates. It checks the contraction algebra, potential range estimates and deterministic conclusions assuming the finite drift inequalities. The manuscript connects the corner construction and integer checker to those inequalities. Certificate acceptance, sample capture, scores and program implementations are external to Lean.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `lcs_le` | [Local](lean/LCSThreshold/Local.lean) | Section 1, optimal subsequences, symmetries and deletion |
| `lcs_witness` | [Local](lean/LCSThreshold/Local.lean) | Section 1, optimal subsequences, symmetries and deletion |
| `common_le` | [Local](lean/LCSThreshold/Local.lean) | Section 1, optimal subsequences, symmetries and deletion |
| `lcs_comm` | [Local](lean/LCSThreshold/Local.lean) | Section 1, optimal subsequences, symmetries and deletion |
| `lcs_compl` | [Local](lean/LCSThreshold/Local.lean) | Section 1, optimal subsequences, symmetries and deletion |
| `trim` | [Local](lean/LCSThreshold/Local.lean) | Section 1, optimal subsequences, symmetries and deletion |
| `one_bit_lipschitz` | [Local](lean/LCSThreshold/Local.lean) | Section 1, optimal subsequences, symmetries and deletion |
| `superadd` | [Limit](lean/LCSThreshold/Limit.lean) | Section 1, superadditivity and finite witnesses |
| `bounded` | [Limit](lean/LCSThreshold/Limit.lean) | Section 1, superadditivity and finite witnesses |
| `constant_is_limit` | [Limit](lean/LCSThreshold/Limit.lean) | Section 1, superadditivity and finite witnesses |
| `finite_threshold_witness` | [Limit](lean/LCSThreshold/Limit.lean) | Section 1, superadditivity and finite witnesses |
| `cube_mgf` | [Cube](lean/LCSThreshold/Cube.lean) | Lemma 1, fair bit exponential bound |
| `pair_mgf` | [Fold](lean/LCSThreshold/Fold.lean) | Lemma 1 and Theorem 4, pair and complement bounds |
| `folded_mgf` | [Fold](lean/LCSThreshold/Fold.lean) | Lemma 1 and Theorem 4, pair and complement bounds |
| `exp_product` | [Repeat](lean/LCSThreshold/Repeat.lean) | Sections 2 and 4, exponential averaging and Markov bound |
| `exp_bound` | [Repeat](lean/LCSThreshold/Repeat.lean) | Sections 2 and 4, exponential averaging and Markov bound |
| `log_average` | [Repeat](lean/LCSThreshold/Repeat.lean) | Sections 2 and 4, exponential averaging and Markov bound |
| `sample_tail` | [Tail](lean/LCSThreshold/Tail.lean) | Theorem 4, exponential tail comparisons |
| `sharp_tail` | [Tail](lean/LCSThreshold/Tail.lean) | Theorem 4, exponential tail comparisons |
| `tail_bound` | [Tail](lean/LCSThreshold/Tail.lean) | Theorem 4, exponential tail comparisons |
| `mean_le_constant` | [Main](lean/LCSThreshold/Main.lean) | Section 1, bound by the supremum |
| `optimal_score_tail` | [Main](lean/LCSThreshold/Main.lean) | Theorem 4 and fixed experiment |
| `feasible_score_threshold` | [Main](lean/LCSThreshold/Main.lean) | Theorem 4 and fixed experiment |
| `lower_confidence_tail` | [Main](lean/LCSThreshold/Main.lean) | Theorem 4 and fixed experiment |
| `fixed_design_error` | [Main](lean/LCSThreshold/Main.lean) | Theorem 4 and fixed experiment |
| `reflected_mean` | [Blocks](lean/LCSThreshold/Blocks.lean) | Theorem 2, reflected prefixes and suffixes |
| `get_common` | [Blocks](lean/LCSThreshold/Blocks.lean) | Theorem 2, reflected prefixes and suffixes |
| `below_common` | [Blocks](lean/LCSThreshold/Blocks.lean) | Theorem 2, reflected prefixes and suffixes |
| `reflected_le` | [Blocks](lean/LCSThreshold/Blocks.lean) | Theorem 2, reflected prefixes and suffixes |
| `reflected_lip` | [Blocks](lean/LCSThreshold/Blocks.lean) | Theorem 2, reflected prefixes and suffixes |
| `pref_sensitivity` | [Move](lean/LCSThreshold/Move.lean) | Section 2, cost of moving a split |
| `grid_bound` | [Grid](lean/LCSThreshold/Grid.lean) | Equation (G), representatives for consecutive splits |
| `diagonal_bound` | [Witness](lean/LCSThreshold/Witness.lean) | Theorems 2 and 3, diagonal maximum and finite witness |
| `transfer_estimate` | [Witness](lean/LCSThreshold/Witness.lean) | Theorems 2 and 3, diagonal maximum and finite witness |
| `finite_transfer` | [Witness](lean/LCSThreshold/Witness.lean) | Theorem 3, estimate at the specified power of two |
| `accumulate` | [Drift](lean/LCSThreshold/Drift.lean) | Equations (1) and (2), accumulated drift and limit |
| `asymptotic_rate` | [Drift](lean/LCSThreshold/Drift.lean) | Equations (1) and (2), accumulated drift and limit |
| `fixed_sharp` | [Exact](lean/LCSThreshold/Exact.lean) | Section 4, fixed margin with symmetry |
| `recorded_tail` | [Exact](lean/LCSThreshold/Exact.lean) | Section 4, observed cutoff with symmetry |
| `score_summary` | [Exact](lean/LCSThreshold/Exact.lean) | Section 4, arithmetic given the replayed total |
| `stored_range` | [Exact](lean/LCSThreshold/Exact.lean) | Theorem 3, certificate inequalities and deterministic implication |
| `chain_range` | [Exact](lean/LCSThreshold/Exact.lean) | Theorem 3, certificate inequalities and deterministic implication |
| `expand_chain` | [Exact](lean/LCSThreshold/Exact.lean) | Theorem 3, certificate inequalities and deterministic implication |
| `expand_step` | [Exact](lean/LCSThreshold/Exact.lean) | Theorem 3, certificate inequalities and deterministic implication |
| `deterministic` | [Exact](lean/LCSThreshold/Exact.lean) | Theorem 3, certificate inequalities and deterministic implication |
| `grid_log` | [Uniform](lean/LCSThreshold/Uniform.lean) | Theorem 3, estimate for all lengths from the cutoff |
| `uniform_witness` | [Uniform](lean/LCSThreshold/Uniform.lean) | Theorem 3, estimate for all lengths from the cutoff |
