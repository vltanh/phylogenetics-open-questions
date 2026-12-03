# Incremental alignment bounds for fixed trees and sequence weights

This draft carries Konagurthu and Stuckey's incremental alignment search to an objective with ancestral reconstruction on a fixed tree, fixed weighted sum-of-pairs terms, or both. Each projection uses its original tree hull and its included pair terms. Fractional resource capacities prevent double counting, including for overlapping projections. The recursion uses one full incumbent budget and preserves the projections of every complete path within that budget.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Prior work and source audit](SOURCE_AUDIT.md)
- [Reference solver](checks/tree_capacity.py) and [synthetic examples](checks/synthetic.py)
- [Draft Lean](lean/TreeCapacity/Main.lean), [pinned dependencies](lean/lake-manifest.json) and [Palomar metadata](lean/palomar/TreeCapacity/formalization.yaml)
- [Standalone source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

From this directory, run the Python 3 standard-library checks.

```sh
python checks/synthetic.py
python checks/verify.py
```

The solver's `Objective` takes strings, a residue alphabet excluding the gap, and either rooted edges with their cost matrices or fixed leaf-pair matrices. Input rows have index labels `0, ..., n-1`. At each leaf column, a Sankoff pass minimizes the cost of compatible ancestral states. The `incremental` entry point returns the exact optimum, retained tables and incumbent budget. Its optional incumbent is an ordered list of tuples of advancing row labels. It otherwise uses the left-justified alignment. Use integers or Python fractions for exact arithmetic. `shift_pair_terms` allows signed linear pair costs by returning equivalent nonnegative tables and an alignment-independent offset. Passing `max_projection=1` gives the unprojected baseline.

The strict quartet example starts with 16 reachable prefix states and retains 10 with pairs and 2 with triples, with exact optimal cost 3. At the prefix consuming row 1 alone, the unrestricted bound from any feasible pair packing is at most 3, while one triple packing gives 11/3. The tests check 9,546 explicit alignments and 28,242 projected prefix occurrences across synthetic fixed objectives. Accuracy on biological sequences, large-instance performance, latent gap-opening histories and estimation of topology or weights during search remain open.

The paper uses support-specific tree projections and cites the earlier pair-capacity method and published weighted sum-of-pairs algorithms. The Lean draft isolates finite resources, conditional minima, the preservation proof interface, the strict quartet calculation, and the weighting identities. All eleven theorem proofs remain explicit placeholders. Lean and Comparator compilation were deferred. The-Anh Vu-Le directed the work. OpenAI Codex developed the construction, implementation, checks, proof draft and Lean statements.
