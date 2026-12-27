# A sharp size bound for indistinguishable networks with different NELP status

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Question](../../../questions/pardi2015.1.json)

Among indistinguishable funnel-free networks with different NELP status on n ≥ 2 taxa, the least possible number of vertices on the NELP side is n + 5. The bound is attained with edge values in {1, 2}. An exact characterization of the edge lengths on the attaining topology gives a realizable common factor of the stem rows.

The example and the size bound concern complete rooted weighted display sets. The common shift obstruction excludes generic assignments and single-valued violators. The finite search decides whether a fixed rational NELP network has any funnel-free competitor violating NELP.

In Section 5 a fork at the root forces a pair of direct terminal lengths at the next branching vertex. Its stem row would have to contain a pair of lengths that gives a collision. Section 6 gives the attaining example. The [companion paper](https://github.com/vltanh/phylogenetics-open-questions/blob/9718f18360344e29244d8cf3b94a25ce0728b6eb/answers/packages/pardi2015.1-two-taxon-reduction/docs/paper.pdf) includes the graph diagram and the pair restriction theorem.

## Exact search

The [program](decide.py) takes a rational funnel-free NELP network as JSON. Use `r` for the root and string vertex names. Sinks are taxon labels. Each outgoing neighbor maps to its finite positive length set, represented as a JSON array of integers or quoted rationals. Run from this directory using Python with the standard library

```sh
echo '{"r":{"b":[1]},"b":{"x":[2],"w":[1]},"w":{"x":[2],"y":[1]}}' | python3 -B decide.py screen
echo '{"r":{"o":[1]},"o":{"t":[1],"v":[1]},"v":{"u":[1],"t":[2]},"t":{"X":[1],"Y":[1]},"u":{"X":[1],"Y":[1]}}' | python3 -B decide.py
python3 -B check.py
```

The `screen` mode tests additive factors on singleton and fork rows of each nonroot branching cone. Output `excluded` certifies there is no indistinguishable funnel-free violator. Output `unresolved` indicates that some cone passes these necessary tests.

The default mode excludes inputs below the size bound. On the topology of Section 6 with a singleton stem it tests the displayed equalities and constructs a competitor whenever they hold. For other inputs it enumerates internal depth subsets and all vertex identifications, then compares full displays. It prints `excluded` or an edge list for a mixed competitor with exact rational lengths. Output names prefixed `internal:` denote the induced internal vertices and `label:` denotes the supplied taxa and root. Theorem 7 bounds the search, but it can exhaust memory or time even on small networks. An interrupted search has no conclusion.

The [tests](check.py) compare the additive test with explicit finite factors, check the example of Section 4 and verify a collision arising from different choices on the same edge.

The tests compare exact row factorizations with the length conditions on the attaining topology and check the returned networks with and without additional root leaves.

## Verification

Lean checks the path and shift implications under the stated transfer hypotheses, the small-cone obstruction on explicit fork tables, the attaining topology's exact row conditions, signed constraints and depth-subset bounds. The network interpretation, use of published path lemmas, vertex count after pair restriction, extension by pendant leaves and search completeness are manuscript arguments. The companion construction verifies the full graph counterexample.

Run these commands from the package root with the pinned Lean toolchain.

~~~sh
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 -B checks/check_routes.py
python3 -B checks/comparator.py
python3 -B checks/package.py
~~~
