# Certifying global–local agreement forests after a matched edge cut

**Partial, bordewich2020.18.** For two rooted binary trees, the program computes all common-edge cluster capacities, a maximum packing of discordant triplet hulls in a specified tree, and an optimal solution among its protected-marker pendant local cuts. On 21 of 34 two-tree PACE cases, the capacity certificate rules out every clustering with at most one matched global edge and at most two arbitrary local cuts per piece. One global and one local cut per piece certify an unbounded family. General practical algorithms for unmatched global edges and internal local cuts remain open. [Original question, §3.15 pp. 145–146](https://doi.org/10.4230/DagRep.9.10.134)

The manuscript separates the published fixed-parameter algorithms, Wu's triplet inequalities, the maximum agreement subtree recurrence and classical subtree packing duality from the new implicit packing algorithm, simultaneous capacities, solver and examples. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex)

## Solver

Use Python 3.10 or later, without external packages. Supply two rooted binary, unweighted Newick trees with distinct positive integer leaf labels on separate lines. PACE comment lines beginning with `#` are accepted.

```sh
python solver.py example.nw --shared-edge -l 2 > result.json
python checks/certificate.py example.nw result.json 2
python solver.py example.nw -g 2 -l 1 --pool 1 4 7
```

The first command tries at most one global cut at any proper shared clade. The second checks the reported lower and upper witnesses against the two input trees. The last solver mode can choose multiple common singleton/global cuts. Use `--exact-g` when the global cardinality is prescribed. Local budget applies in every post-global common-cluster quotient. Negative synthetic labels identify protected markers internally.

`witness` supplies the global clade or isolated taxa and the local pendant cuts indexed by component and postorder quotient root. Their total is an upper bound for both unrestricted minimum cut counts. `packing_tree` chooses the input whose mutually disjoint hulls give `lower_bound`. Equality certifies unrestricted optimality. A null witness after exhaustion means the supplied candidate/pendant-local class has no solution. For the one-edge search, if `capacity_exclusions == tested` with null witness, the bound excludes *arbitrary* local edges under that global restriction. A solver can terminate before enumerating all candidates once an optimal witness is obtained.

## Reproduction

```sh
python checks/verify.py
python checks/benchmark.py /path/to/tiny02.tar /path/to/pace26_exact_pub_v2.tar.gz
```

The first check enumerates all 11,261 ordered tree pairs on one through five leaves. It independently computes single-deletion and matched-edge group counts, restricted optima, rooted agreement forests from explicit edge subsets, and maximum disjoint conflicting hulls. It checks both local solvers and 385 additional packing optima on six through twelve taxa. The benchmark checks every reported packing and agreement witness, consumes only the two-tree members of both official archives, and prints individual timings. The archived x86-64 Linux, CPython 3.14.10 run reports seconds excluding parsing. A second full replay independently checked its witnesses and reproduced all nontiming columns. [Output](checks/benchmark.csv) · [PACE archives](https://pacechallenge.org/2026/)

| Data | SHA-256 |
| --- | --- |
| tiny02.tar | 13502d308129a6becadd15abe064a48ff4782a2da829009c9d764838f0c1dcfe |
| pace26_exact_pub_v2.tar.gz | 34f8ced35f8ee3bc430da81a12782bce1809ccb1920e26b4dd6c9708cb6cb9b8 |

## Formalization

The standalone source includes Lean definitions, ten draft theorem statements and the Palomar Challenge, Solution, Comparator configuration and v0.4 metadata. All ten library proof bodies contain `sorry`. The challenge mirrors them; solution declarations forward to the library. The PDF build, metadata/schema validation, registry static source inspection, shared-definition synchronization and Python checks ran. Lean compilation, kernel verification, Comparator execution and registry submission are deferred. The Lean statements cover agreement and acyclic gluing, local minima, capacities, packing duality/lower bounds, and the comb construction. The algorithmic runtime and implementation remain in TeX and Python.
