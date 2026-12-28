# A three-parent obstruction to recovery from tree-average distances

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md) · [Archive](palomar-source.zip)

The single-side criterion fails at indegree three even with strictly positive normal lengths. On a normal network with an observed root and a hybrid of outdegree one, a fork separates one parent from both others. The entire positive fiber of a distance matrix is parametrized by an inheritance probability t in (1/8, 3/8). The law and the arc lengths both vary. Specified positive inheritance determines lengths at arbitrary degree. Unknown laws can be recovered at hybrids satisfying an observable determinant condition, in particular with exclusive positive private forks.

The directed graph and root are known. The root is observed, incoming hybrid arcs have length zero, and parental choices are independent. The counterexample keeps Willson’s requirement of a side witness for at least one parent, excluding every remaining parent from the fork’s descendants. Stronger witness requirements are separate conditions. The positive results allow nonnegative normal lengths except where strict positivity is stated.

## Exact reconstruction

The programs accept rooted distance matrices with nonnegative normal lengths. Vertex indices follow a topological ordering with root 0. The observation list gives the row and column order in the distance matrix. Use integers, decimals or rational strings such as `"1/3"`.

```sh
python3 -B infer_lengths.py checks/example.json
python3 -B infer_parameters.py checks/unknown-example.json
```

The [length inverse](infer_lengths.py) expects a probability vector in parent order for each vertex. The [joint inverse](infer_parameters.py) accepts an optional `known_probabilities` object keyed by hybrid index, with a complete probability vector at each specified hybrid. It uses external observations for the remaining hybrids. Failure to find independent rows only rules out this certificate. Check `exact_model_fit` for consistency of all distances and recovered lengths.

The interval example in [the exact tests](checks/verify_unknown.py) uses independent enumeration of the displayed trees, including the boundary with a zero pendant length. The [source archive](checks/build_archive.py) covers this package. Related variants have their own sources.
