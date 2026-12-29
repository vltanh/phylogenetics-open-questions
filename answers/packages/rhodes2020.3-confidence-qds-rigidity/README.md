# Confidence weighting for the quartet distance supertree

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

For [Rhodes's confidence-weighting question](https://doi.org/10.1109/TCBB.2019.2917204) (`rhodes2020.3`), score each candidate quartet by how well its possible extensions agree with nearby reports. Charge the given confidence for each mismatch. Feed the cheapest resolutions into the ordinary QDS formula and reconstruct from the distance matrix.

The method recovers the exact tree matrix for arbitrary positive confidences on correct, complete data. Missing reports can have weight zero. The paper gives an exact local error threshold for heterogeneous weights and a test for unique maximum weighted agreement. With unit weights, fewer than (n−3)/2 errors suffice. No method can guarantee recovery at the next integer budget. The method costs O(n⁵) arithmetic and comparison operations.

Multiplying the QDS separation counts directly by confidence can force an incorrect neighbor-joining merge even on correct data. Universal additivity of that formula requires constant weights.

## Example

Run the [decoder](confidence_qds.py) with standard Python.

```sh
python3 -B confidence_qds.py examples/conflict.json
```

In the [example](examples/conflict.json) the call ac|bd has confidence 1 and be|cd has confidence 3. The decoder returns ab|cd, with total loss 1 and alternative lower bound 3. Interchanging those confidences returns ac|bd.

Use a JSON object with a list of distinct string names in `taxa` and a list of `reports`. Each report has `pairs` containing two disjoint pairs of names and a nonnegative `confidence`, a number or a fraction string. Supply at most one report per four-set. Omissions have confidence zero. Exact rational arithmetic determines each score.

The output gives the QDS matrix, decoded quartets and unrooted neighbor-joining topology. Leaf IDs are zero-based positions in `taxa`. Higher IDs designate internal vertices. For each sorted quartet, labels 0, 1 and 2 pair its first leaf with its second, third and fourth leaf respectively. Scores use that order and ties select the smallest label.

Check `displays_decoded` before interpreting `decoded_loss` as the returned tree's loss. The tree is a heuristic when the decoded table is incompatible. A true `unique_weighted_optimum_certified` proves that no other binary topology attains as much agreement. A false value leaves optimality undecided. See the [assumptions](docs/REPORT.md) and [exact checks](checks/VERIFICATION.md).
