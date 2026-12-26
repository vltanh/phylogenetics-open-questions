# Bipartition cover guarantees from partial species trees

The [manuscript](docs/paper.pdf) gives a finite-sample bipartition-cover bound using rooted clades known in advance. It assumes one lineage per taxon and independent exact gene trees under the multispecies coalescent. Completion on a species edge witnesses its split. Positive association yields a product lower bound, and grouping splits into blocks improves the bound for a resolved tree.

For a partially resolved rooted tree, the subset search minimizes the product over its binary refinements and returns an attaining refinement. Known stem lengths may have stronger lower bounds. The six-taxon example at 90% confidence and minimum length `log 2` needs seven loci by McNulty’s topology-free bound and five when the two unresolved root clades are specified. These are sufficient budgets.

Run the exact Python checks and example with the standard library.

```sh
python3 checks/verify.py
python3 code/bound.py examples/six-root-clades.json 5
python3 code/bound.py examples/six-resolved.json 5 --block-size 3
```

The input uses rational upper bounds `q_upper = exp(-t)`. Each optional `edge_caps` entry gives a proper clade and an upper bound on the transform of its actual stem length in the full tree. The bound of a valid refinement remains conservative when additional timing constraints rule out simultaneous equality of the supplied minimum lengths.

The [review](docs/REPORT.md) describes the mathematics and evidence. The [Lean proofs](lean/PartialCover/Verified.lean) establish finite association, inclusion-exclusion, count-order preservation, frontier dominance and the arithmetic example. The manuscript gives their multispecies coalescent interpretation and the subset search.

```sh
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```
