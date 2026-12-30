# Unique trinet display, ordered sides and weighted reconstruction

Among reduced rooted 1-nested networks, deciding exactly one realization is US-complete and is NP-complete if and only if $\mathrm{NP}=\mathrm{coNP}$. Counting is $\#\mathrm P$-complete even for reports of types $T_1$ and $S_2$ covering every taxon pair with a common bottom for all $S_2$ reports. A cut-based algorithm maximizes weighted agreement and counts optimizers in $2^{O(n)}\operatorname{poly}(|I|)$ time. Exact display counting also takes $61^h\operatorname{poly}(|I|)$ time for $h$ missing cells.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Weighted agreement](../../../questions/huber2012.4.json) · [Aho and Min-Cut](../../../questions/huber2012.5.json) · [Uniqueness](../../../questions/huber2012.6.json) · [Excluding specific trinets](../../../questions/huber2017.1.json)

## Interpretation

US asks whether a polynomial-time verifier has exactly one polynomially bounded witness. Multiple witnesses give a negative instance. The comparison is among reduced 1-nested networks as in [Huber and Moulton, Section 8](https://doi.org/10.1007/s00453-012-9659-x). Allowing arbitrary unrecoverable competitors makes uniqueness impossible. Polynomial recognition within the class is equivalent to $\mathrm P=\mathrm{NP}$.

The [reduction](reduction.py) uses a common bottom labelled 0. Its signed clause input reserves variable 1 for false, so literal `-1` is true. The seed and complement constraints compile signed occurrences into same-side links. Every pair occurs in a report. The case excluding $S_2$ alone is outside the hardness result.

## Reproduction

```python
from reduction import t1
from solve import completions, optimum
from mincut import greedy

taxa = range(4)
reports = [t1(0, 1, 2), t1(0, 1, 3)]
count, witnesses = completions(taxa, reports)
weighted = [(t, 1) for t in reports]
loss, multiplicity, optimizers = optimum(taxa, weighted)
assert loss == 0 and count == multiplicity
candidate = greedy(taxa, weighted)
```

Use distinct integer labels and nonnegative integer weights. [Grammar](grammar.py) defines the canonical terms. The [exact solver](solve.py) returns up to two examples and counts all optima including ties. It uses the single exponential algorithm in the number of taxa. The algorithm parameterized by missing triples in Section 1 uses the published dense decoder. [Min-Cut](mincut.py) is a polynomial heuristic with exact recovery of compatible positive-weight rooted triplets. Run `python3 -B verify.py` for the [test suite](verify.py), including [graph restriction](graphs.py), dense tables, sparse conflicts, weighted ties, cut values and circuit witnesses.

## Formal scope

Lean proves the layer equalities, separation and ordering of paired slots, linear order construction, model bijection under the graph interface, gate and complement identities, exact witness tests, dense completion correspondence and bounds, and weighted cost, count and cut recurrences. The manuscript proves the graph interface, trace grammar, reduction and complexity claims and gives the minimum-cut heuristic. The dense decoder is a published input.

[Definitions](lean/TrinetOrder/Defs.lean) specify the layout constraints and charge model. [Layers](lean/TrinetOrder/Layers.lean) and [Construction](lean/TrinetOrder/Construction.lean) use the graph implications in the proof of Theorem 2. [Dynamic](lean/TrinetOrder/Dynamic.lean) proves the optimization rules and [Tables](lean/TrinetOrder/Tables.lean) treats the certificates and Boolean constraints.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/TrinetOrder/Solution.lean). The [Challenge](lean/palomar/TrinetOrder/Challenge.lean) imports definitions and uses statement placeholders for the independent comparison.

| Declaration in `TrinetOrderChallenge` | Manuscript or source |
|---|---|
| `apart` | Section 3, layer and order implications |
| `layers` | Section 3, layer and order implications |
| `extractModel` | Section 3, layer and order implications |
| `distinct` | Section 3, layer and order implications |
| `rigid` | Section 3, layer and order implications |
| `gate` | Section 3, construction and bijection |
| `transitive` | Section 3, construction and bijection |
| `rises` | Section 3, construction and bijection |
| `encode` | Section 3, construction and bijection |
| `bijection` | Section 3, construction and bijection |
| `route` | Section 4, weighted recurrence |
| `decompose` | Section 4, weighted recurrence |
| `combine` | Section 4, weighted recurrence |
| `alternatives` | Section 4, weighted recurrence |
| `cut` | Section 5, crossing capacity |
| `prune` | Section 5, strict pruning |
| `completeTables` | Section 1, completion certificates |
| `capacity` | Section 1, completion certificates |
| `dummy` | Section 3, dummy witness |
| `intersection` | Section 3, uniqueness in DP |
| `unsigned` | Section 3, complement symbols |
| `seed` | Section 3, tautological seeds |
