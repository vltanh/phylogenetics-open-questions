# Optimizing occupied mutation vertices in a FlexTree

Draft answer to [`vijayasatya2006.1`](../../../questions/vijayasatya2006.1.json). Choose mutation parents subject to the genotype path constraints, then minimize the number of vertices occupied by the resulting haplotypes. The constraints and costs are local to each candidate parent, so disjoint connected components are solved independently.

The solver takes the source algorithm's rooted, polarity-normalized, column-ordered genotype matrix. It can optionally read the column and partition tables of a FlexTree to narrow the search. The JSON example is synthetic and uses the shape of the partition in the source Table 3. The group fields document the grouping. The solver obtains exact correlations from the row constraints after expanding the parent alternatives. It does not run the original OPPH constructor.

```sh
python3 checks/endpoints.py checks/example.json
python3 checks/verify.py
python3 checks/package_submission.py
(cd submission && sha256sum --check SHA256SUMS)
```

The fields use mutation IDs 1 through the number of columns; the root has ID 0. A fixed column supplies `{"parent": id}`; a flexible entry supplies `{"f_parents": [first, second]}` with `null` for a deferred second entry; a partitioned entry includes `{"partition": "id", "group": 0}`. The `partitions` map gives each partition's `parents` list. Optional `forced_ends` may supply additional ending vertices known from the original OPPH splitting rules to occur in every feasible tree. The output includes the final parents, row endpoint vertex IDs and chosen haplotypes as bit masks.

Independent checks compare 650 cases with literal phasing and 650 restricted-domain cases with literal mutation trees. The 45-component example represents (2^{45}) complete choices and uses 135 search nodes. This is an exact solver with exponential worst-case behavior for a large connected component.

The TeX/PDF and standalone pinned Palomar sources are included. Eight Lean proofs are unfinished, and Lean and Comparator execution were deferred.
