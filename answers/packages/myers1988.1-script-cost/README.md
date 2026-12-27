# The cost of returning an alignment as an integer script

With lengths supplied and one integer per replacement as in Myers and Miller, a constant-time affine score can require a linear-length optimal script. A packed binary example separates the bounds even at positive mismatch cost and positive optimum. For arbitrary fixed nonnegative integer affine costs, a midpoint algorithm streams a script in $O(mn+m+n+1)$ time and $O(1+\min(m,n))$ working words including the stack.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/myers1988.1.json) · [Published bounds](../myers1988.1-traceback-bounds/README.md)

## Scripts and work space

The input lengths are given. Only accesses made to the input are charged. Work space excludes the read-only strings and emitted words. Each integer written takes time, even when the caller consumes it immediately. The [paper by Myers and Miller](https://doi.org/10.1093/bioinformatics/4.1.11) uses zero for one replacement, positive integers for insertions and negative integers for deletions. The lower bound applies to every optimal script in this format. It leaves open questions with compulsory linear work or compressed match runs.

[stream.py](stream.py) returns any one minimum-cost conversion. It accepts a replacement cost function, an opening charge and an extension charge, in that order. Use nonnegative integers. It groups adjacent gaps between replacements, emitting insertions before deletions. It makes no further promise about ties.

```python
from stream import trace

ops = trace("ACCT", "ACT", lambda a, b: 3 * (a != b), 2, 1)
print(list(ops))
```

[packed.py](packed.py) implements the unit opening, zero extension and mismatch cost two of Section 3. `pack` prepares a binary string outside the timed scan. Both inputs must use the same positive width. Python simulates operations on bounded words. The running time in the draft is for the word RAM.

```python
from packed import pack, score, script

data = pack("1001", 3), pack("001", 3), 3
assert score(*data) == 1
assert list(script(*data)) == [-1, 0, 0, 0]
```

Run `python3 -B check.py` to compare [script replay](check.py) with an independent dynamic program over all gap lengths.

## Proof map

Lean proves the scalar optima over arbitrary scripts, the forced output lengths, the prefix and suffix test, and explicit inequalities separating output from both score budgets. It checks a changed-letter lemma, a profile recurrence, area and stack bounds under the split and pending task invariants, and the cut and wavefront lemmas. The RAM cost interpretation and the connection of the algorithms to the invariants are in the manuscript. The Python programs are tested separately.

[Definitions](lean/TraceCost/Defs.lean) describe each script by its strings, cost and command count. `Best` includes existence and minimality. `Rectangle` accounts for internal area. `Pending` records whether a deletion marker is on top, the total width of the pending tasks and the record count.

From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The audit covers the library and [Solution](lean/palomar/TraceCost/Solution.lean). The [Challenge](lean/palomar/TraceCost/Challenge.lean) imports definitions and uses statement placeholders for the independent comparison.

| Declaration in `TraceCostChallenge` | Manuscript or source |
|---|---|
| `lower` | Section 2, flat replacement table |
| `attain` | Section 2, flat replacement table |
| `optimum` | Section 2, flat replacement table |
| `forced` | Section 2, flat replacement table |
| `obstruction` | Section 2, flat replacement table |
| `no_constant` | Section 2, flat replacement table |
| `same` | Section 3, unit-cost gaps |
| `zero_iff` | Section 3, unit-cost gaps |
| `one_gap` | Section 3, unit-cost gaps |
| `prepend` | Section 3, unit-cost gaps |
| `deliver` | Section 3, unit-cost gaps |
| `classified` | Section 3, unit-cost gaps |
| `shorter` | Section 3, prefix and suffix criterion |
| `test` | Section 3, prefix and suffix criterion |
| `scan` | Section 3, prefix and suffix criterion |
| `overhead` | Section 3, packed separation |
| `separation` | Section 3, packed separation |
| `positiveScore` | Section 3, packed separation |
| `packed` | Section 3, packed separation |
| `half` | Section 5, split area and stack |
| `area` | Section 5, split area and stack |
| `work` | Section 5, split area and stack |
| `frontier` | Section 5, split area and stack |
| `space` | Section 5, split area and stack |
| `vertex` | Section 6, sufficient cut condition |
| `wave` | Section 6, score recurrence |
| `balance` | Section 6, opening surcharge |
| `profiles` | Section 4, profile lower bound |
| `positive` | Section 4, single-letter change |
