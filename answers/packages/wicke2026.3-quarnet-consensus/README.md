# Exact quarnet consensus on semi-directed level-1 networks

Given conflicting graph profiles or weighted four-taxon observations, the exact solver returns a binary triangle-free semi-directed level-1 network of minimum aggregate disagreement. The tree of blobs, hybrid arms and circular orders can all vary. Each observation is a quartet tree split or a cycle with a marked hybrid and opposite leaf.

[Wicke et al.](https://doi.org/10.64898/2026.10.31.763369) discuss frequency-based consensus in Section 4. The [paper](docs/paper.pdf) and [TeX source](docs/paper.tex) give the following results for [wicke2026.3](../../../questions/wicke2026.3.json).

* A subset algorithm optimizes over the entire candidate class in `O(n⁴ 5ⁿ)` operations and `O(n⁴ + 4ⁿ)` words after tabulating the penalties. It is intended for small taxon sets.
* A reverse pass computes the least number of additional unit observations needed to make any specified quartet view appear in some optimal network. It uses the same asymptotic time and space as the optimization.
* A network that realizes the strict frequency plurality on each quartet is the unique optimal labelled semi-directed network.
* The decision problem is NP-complete even when the inputs are four networks on the same single gall. The hardness holds whether the candidate must keep that scaffold or can use any topology in the class.
* With a specified gall, hybrid and pendant trees, the [order solver](checks/consensus.py) uses `O(Md⁴ + d⁴ 2ᵈ)` arithmetic operations for `M` input orders and `d` nonhybrid attachments.

The [scope and sources](SELECTION.md), [proof map](docs/FORMALIZATION.md) and [verification guide](VERIFICATION.md) distinguish the finite Lean statements from their graph and complexity interpretations.

## Network input

Use Python 3.10 or newer with the standard library.

```sh
python3 -B checks/level_one.py checks/level_example.json --support
```

The optional `--support` flag reports `extra_votes` for each view, including those with zero frequency. A value of zero means that some optimal network displays the view. An additional vote means a unit observation on one quartet. The bound permits repeated votes and does not measure the number of whole networks that would have to be added.

The [example](checks/level_example.json) has a unique optimum of 10, compared with scores 11, 12, 14 and 11 for the individual inputs. Its consensus has one cycle in the order `C, AB, D, E`, with hybrid at `C` and a cherry on `A,B`. The quartet `ACDE` has a frequency tie. Only the cycle with hybrid `C` opposite `D` is optimal there. One more vote for `AD|CE` lets a tree share the optimum.

[The solver](checks/level_one.py) accepts a JSON object. Provide a list `taxa` of distinct nonempty strings, with at least four names. The optional `profile` contains networks on those taxa. In each graph, `edges` lists undirected pairs of vertex names, `labels` maps leaf vertices to taxa, and `hybrids` lists the marked vertices. Each mark directs its incident cycle edges into that vertex. The solver checks degrees, connectedness, simplicity, disjoint cycles of length at least four, the hybrid marks and existence of a root. The output includes the optimal graph, score and one admissible rooting leaf `root_at`. The objective compares semi-directed views and does not infer a historical root.

The optional `rows` field adds observations to the profile counts and can be used on its own. A split lists the first pair followed by the second. A cycle starts at its hybrid and follows the cyclic order, so its third entry is the opposite taxon. A weight defaults to one and must be a nonnegative integer. Repeated rows accumulate, missing quartets have zero cost and tied minima are allowed.

```json
{
  "taxa": ["A","B","C","D"],
  "rows": [
    {"cycle": ["C","A","D","B"], "weight": 5},
    {"split": ["A","B","C","D"], "weight": 3}
  ]
}
```

## Specified gall

```sh
python3 -B checks/consensus.py checks/example.json
```

For this solver the hybrid is implicit. Supply `profile` as permutations of the same ordinary ports. Optional positive integer `sizes` and `hybrid_size` specify the pendant group sizes. For aggregate observations instead use the following format.

```json
{"ports":["a","b","c","d"],"rows":[[["a","b","c"],5],[["a","c","b"],3],[["a","c","b","d"],7]],"fixed":2}
```

A triple selects its middle letter opposite the hybrid. A quadruple specifies the first pair against the last. Weights include attachment multiplicities. The optional `fixed` term adds unavoidable disagreements.
