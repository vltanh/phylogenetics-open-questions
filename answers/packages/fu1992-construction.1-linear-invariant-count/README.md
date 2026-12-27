# Counting balanced-transversion invariants

The [manuscript](docs/paper.pdf) gives exact invariant counts for the Fu–Li balanced-transversion model on every rooted binary tree. It also counts the intersection over every physical root edge and proves that the rooted caterpillar attains the minimum rooted count. The corrected sequential recurrence gives 906 at six leaves.

Run the Newick calculator with Python 3.

```sh
python3 algorithm/count_invariants.py '((A,B),(C,D));'
python3 algorithm/count_invariants.py '(A,(B,(C,D)));'
python3 algorithm/count_invariants.py --scope weak '((A,B),(C,D));'
```

The results are 68 and 54 for the two rooted shapes and 16 for the intersection. The [eleven-state table](docs/weak-state-table.md) explains the all-rootings count.

The [Lean proofs](lean/TransversionCount/Main.lean) and [Palomar metadata](lean/palomar/TransversionCount/formalization.yaml) are in `lean/`. Run `lake build` from that directory. The proofs cover the matrix model, the rooted count and its minimum, both corrections to the paper, and the all-rootings count and sequential closed form.
