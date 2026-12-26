# Optimizing occupied mutation vertices in a FlexTree

Answer to [`vijayasatya2006.1`](../../../questions/vijayasatya2006.1.json). Choose mutation parents subject to the genotype path constraints, then minimize the number of vertices occupied by the resulting haplotypes. The constraints and costs are local to each candidate parent, so disjoint connected components are solved independently.

The solver takes the source algorithm's rooted, polarity-normalized, column-ordered genotype matrix. It can optionally read the column and partition tables of a FlexTree to narrow the search. The JSON example is synthetic and uses the shape of the partition in the source Table 3. The group fields document the grouping. The solver obtains exact correlations from the row constraints after expanding the parent alternatives. The matrix preprocessing and FlexTree construction are supplied by the source algorithm.

```sh
python3 checks/endpoints.py checks/example.json
python3 checks/verify.py
python3 checks/package_submission.py
(cd submission && sha256sum --check SHA256SUMS)
```

The fields use mutation IDs 1 through the number of columns; the root has ID 0. A fixed column supplies `{"parent": id}`; a flexible entry supplies `{"f_parents": [first, second]}` with `null` for a deferred second entry; a partitioned entry includes `{"partition": "id", "group": 0}`. The `partitions` map gives each partition's `parents` list. Optional `forced_ends` lists extra endpoint assertions to check against the returned optimum. The search bound uses the forced maxima proved by the row conditions. The output includes the final parents, row endpoint vertex IDs and chosen haplotypes as bit masks.

Independent checks compare the optimizer against literal phasing and parent-tree enumeration. The disjoint-component fixture illustrates the search reduction. A large connected component can still require exponential work.

[Lean proofs](lean/FlexEndpoints/Results.lean) cover the forced maximum, degree sum, count of heterozygous endpoints, homozygous endpoints and the occupancy and decomposition identities. The manuscript gives the general row-path characterization and the exact branch search. [Paper](docs/paper.pdf) · [Source audit](docs/SOURCES.md) · [Archive](submission/palomar-submission.tar.gz)
