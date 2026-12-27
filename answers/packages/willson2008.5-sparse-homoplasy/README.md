# Recovering networks and ancestral genomes with sparse normal-vertex homoplasy

**Claimed. AI reviewed and Lean verified.** [Willson's question](https://doi.org/10.1016/j.jtbi.2008.02.015) asks for a way to allow homoplasy at normal vertices while recovering the network and genomes. The model permits up to `e` unknown exceptional sites with up to `g` extra gains and `l` losses on arcs into normal vertices per site.

For a clock network with `g + l ≥ 1` and at least `g + l + 2` normal children per hidden vertex, the sampled rows determine the labelled graph and every realized state if each required family has at least `e + 1` clean witnesses. The families are the origins at each nonroot normal vertex and the losses from each hybrid parent at its hybrid child. The witnesses in a family can have different observed patterns. Both bounds are sharp in the worst case.

The clock gives increasing integer levels, with a unique source and exactly two parents one level below each hybrid. A hybrid parent has indegree one and no other hybrid child. For topology alone the degree requirement is two normal children per hidden vertex and three per hidden grandparent of a hybrid. A clean ambiguity shows why sampled siblings alone can fail to secure topology under the temporal interpretation.

* [Paper](docs/paper.pdf), [TeX](docs/paper.tex) and [source review](SOURCE_AUDIT.md)
* [Proof map](docs/FORMALIZATION.md) and [end-to-end recovery](lean/SparseHomoplasy/Recovery.lean)
* [Challenge](lean/palomar/SparseHomoplasy/Challenge.lean), [Solution](lean/palomar/SparseHomoplasy/Solution.lean) and [Comparator](lean/palomar/SparseHomoplasy/comparator.json)
* [Verification](VERIFICATION.md), [standalone archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

## Decoder

Run from the package root with Python 3 and assertions enabled.

```sh
python3 -B checks/verify.py
python3 -B checks/solve.py <<'JSON'
{
  "samples": {
    "r": [],
    "a": [0, 1, 2, 3, 10],
    "b": [0, 1, 4, 5, 10],
    "c": [0, 1, 6, 7],
    "d": [0, 1, 8, 9]
  },
  "root": "r",
  "exceptional_sites": 1,
  "extra_gains": 1,
  "losses": 1,
  "sites": [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
}
JSON
```

The example has a hidden vertex ancestral to `a`, `b`, `c` and `d`. Its positive sites are `0` and `1`. The additional site `10` can arise independently at `a` and `b`, and `11` is an observed zero column.

The input maps each observed name to its positive site IDs. Use consistently comparable IDs, such as integers. The optional `sites` array includes invariant zero columns. The default `method` is `direct`. Under the alternative promise that every required family has a clean witness of observed frequency exceeding `exceptional_sites`, use `"method": "frequent"`. Both modes decode the original alignment.

The JSON result gives `arcs` on integer identifiers, `labels` for sampled identifiers, positive calls in `genomes` and any inconclusive calls in `unresolved`. Local calls below the degree bound remain valid under the topology and mutation promises. For topology alone, `peel(samples, root, tolerance)` allows arbitrary corruption in columns outside the clean set, including in the sampled root row. The full genome decoder requires the root state to be zero at every site. The decoder assumes the selected model. Rejection of some invalid inputs does not constitute a general test for the existence of a legal history.
