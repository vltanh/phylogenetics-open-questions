# Subquadratic excess for binary near-perfect phylogeny

**Claim for `awasthi2012.1`.** For binary data of optimum Hamming Steiner length $d+q$, a deterministic polynomial-time construction gives length at most $d+1920q(1+\log((24q+1)(3q+1)))$, hence $d+O(q\log(q+1))$. Here $d$ counts varying coordinates. The algorithm allows repeated columns and needs no estimate of $q$. When an observed terminal is within distance two of every terminal, a separate algorithm gives $d+2q$.

Theorem 1 answers the $d+o(q^2)$ question on p. 27 for unrestricted binary data, with a deterministic polynomial running time in the explicit input size. The stronger $d+O(q)$ question on p. 35 remains open in general. Proposition 6 gives linear excess under the observed radius-two hypothesis.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Construction](general.py) · [Lean statements](lean/palomar/ExcessFlow/Solution.lean)

## Why constrain excursions?

Remove the endpoints of a maximal matching of incompatible binary splits. The other coordinates form a tree, but insisting on using every edge of that tree just once can be expensive. A linear program allows extra crossings. It measures traffic for each terminal pair separately. If a path starts and ends on the same side of a split, each excursion across it needs a return trip. This gives a constraint on traffic in terms of the excess crossings of that split.

Contract edges with large excess and include their bits in the residual labels. For each split of the residual labels, paths between opposite colours give a bound on how many vertices need that split. Minimum cuts assign the labels consistently along a hierarchy. The logarithmic loss depends on the residual alphabet, whose size is bounded in terms of $q$ alone.

The question appears in [Awasthi et al., pp. 26 to 27 and 35](https://doi.org/10.1007/978-3-642-32512-0_3). The partition proof uses the ordering argument of [Fakcharoenphol, Rao and Talwar](https://doi.org/10.1016/j.jcss.2004.04.011). The radius-two construction uses [Miller and Perkel, Section 4](https://sites.miamioh.edu/millerz/files/2022/01/Steiner192.pdf#page=15).

## Running the constructions

Both programs accept a JSON list of binary strings of equal length. The output contains the terminals and the unit-Hamming edges. Use Python 3.10 or later with assertions enabled. The general construction uses SciPy and NetworkX. The radius-two solver and its oracle use the standard library.

```sh
echo '["00101","00111","11000","11011","00100","01010"]' | python3 -B general.py
echo '["000","100","110","011","101"]' | python3 -B solver.py
python3 -B check.py
python3 -B verify.py
```

`general.py` asks HiGHS for a proposed optimum. It reconstructs rational primal and dual vectors and checks feasibility and equality of objectives. The subsequent decisions use exact arithmetic. Failure to reconstruct a certificate raises an error. The runtime proof in the manuscript uses polynomial-time rational linear programming. The experimental implementation represents all pair flows explicitly, so memory use can grow quickly.

`check.py` computes independent small-cube optima by enumerating connected sets and tests the radius-two solver. `verify.py` checks the flow construction against these optima and exercises repeated coordinates and a case with no observed radius-two centre.

## Formal scope

Lean verifies the flow escape inequality, the disjoint path and separator bounds with their rooted path hypotheses, least cut consistency, the harmonic estimate, the cost calculation from the stated certificates and the radius-two component inequality. The manuscript constructs the compatible tree, feasible program, cells, partitions and cube paths and proves polynomial running time. The full algorithm and its implementation have no end-to-end Lean proof.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

The [Challenge](lean/palomar/ExcessFlow/Challenge.lean) provides independent statement placeholders for the [comparator](lean/palomar/ExcessFlow/comparator.json). The audit covers the library and Solution.

| Declaration in `ExcessFlowChallenge` | Manuscript |
|---|---|
| `escape` | Lemma 4, conservation on a coloured cell |
| `charge` | Lemma 4, sum over owners |
| `leak_budget` | Lemma 4, incidence budget between cells |
| `packed` | Lemma 4, charge for the selected paths |
| `nested` | Lemma 3, nested prescriptions |
| `separate` | Lemma 3, disjoint prescriptions |
| `least_exists` | Section 5, least optimal port set |
| `harmonic_bound` | Lemma 5, radii per pair in centre order |
| `radius_total` | Lemma 5, weighted sum over pairs |
| `refinement` | Lemma 5, geometric sum after refinement |
| `dyadic` | Lemma 5, minimum in each disjoint band |
| `binary_step` | Lemma 2, representative potential at a fork |
| `witness_price` | Lemma 2, program value from the witness estimates |
| `contract` | Section 4, contracted count and residual mass |
| `level` | Theorem 1, link costs at one level |
| `total` | Theorem 1, aggregate cost given the separation estimates |
| `radius_two` | Proposition 6, the component inequality |
| `log_harmonic` | Theorem 1, logarithmic bound on the harmonic sum |
| `logarithmic` | Theorem 1, length from the witness and rounding bounds |
| `transversal` | Lemma 4, greedy selection for rooted path families |
| `hit_cost` | Lemma 4, colouring reachable ports outside the separator |
| `port_charge` | Lemma 4, mixed bags from packing and incidence separation |
| `two_sides` | Lemma 4, one outward orientation per cut edge |
