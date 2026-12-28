# Dated TreeNet reconciliation with horizontal gene transfer

**Claimed solution to [hellmuth2019.4](https://doi.org/10.1007/s00285-019-01414-8), Section 10.** The host is to be constructed from a rooted gene tree on at least two species. Speciations, duplications, transfer vertices and transferred child edges are given. A transfer uses incomparable donor and recipient positions, with a landing arc open at the donor event date.

Delete the transferred edges. The species below a vertex in the resulting forest form its **vertical support**. A simple host with a dated reconciliation exists exactly when no transfer goes to a gene leaf whose species is in its donor's vertical support. A transfer to an internal event can succeed even when the two supports overlap.

The [paper](docs/paper.pdf) gives a construction with exact support at every image. If every hybrid must be the parent of a species leaf, exact support requires one more condition. Each speciation must reach distinct species vertically. These tests suffice, and the construction uses at most one hybrid per repeated species. Its indegree excess is at most the number of gene leaves minus the number of species. A family of examples attains both bounds even against exact-support competitors with arbitrary hybrid placement.

## Example

The [input](checks/example.json) has a transfer at the root, a vertical gene leaf in species `0` and a transferred gene leaf in species `1`. The [terminal construction](checks/example-network.json) needs no hybrids. The donor lies on the arc to `0` and the landing is on the arc to `1`.

```sh
python3 -B checks/construct.py checks/example.json
python3 -B checks/construct.py checks/example.json --model paired
python3 -B checks/construct.py checks/example.json --model ghost
```

The [constructor](checks/construct.py) uses parallel arrays indexed by vertex. Set `parent` to the parent index or `-1` for the root, `event` to `L`, `S`, `D` or `H`, `species` to a leaf's string or integer label or `null` internally, and `transfer` to a Boolean flag on the incoming edge. The root flag is false.

The default `auto` mode chooses `terminal` when possible and otherwise tries `paired`. These models have no parallel arcs. The `ghost` mode requires a positive transfer count and the observability conditions in the paper. It preserves the outdegree of every internal event and permits parallel arcs. Output uses separate arc identifiers and exact rational dates.

## Verification

See the [Lean library](lean/GhostTransfer.lean), [proof map](docs/FORMALIZATION.md), [scope report](docs/REPORT.md) and [verification commands](VERIFICATION.md). The [Challenge](lean/palomar/GhostTransfer/Challenge.lean), [Solution](lean/palomar/GhostTransfer/Solution.lean), [Comparator configuration](lean/palomar/GhostTransfer/comparator.json) and [metadata](lean/palomar/GhostTransfer/formalization.yaml) specify the formal targets. The [source archive](palomar-source.zip) includes the [manuscript source](docs/paper.tex) and [finite tests](checks/verify.py).
