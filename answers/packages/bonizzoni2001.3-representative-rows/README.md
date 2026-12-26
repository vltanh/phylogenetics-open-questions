# Approximating sum-of-pairs alignment at small average edit distance

**Partial answer to `bonizzoni2001.3`.** For a fixed rational symbol and gap metric let $D$ be the sum of minimum pair costs divided by the square of the row count, and $N$ the input size. At every fixed precision $\varepsilon>0$ a deterministic $(1+\varepsilon)$ approximation takes $2^{O_\varepsilon((D+1)\log(D+2))}N^{O(1)}$ time. This gives a PTAS when $(D+1)\log(D+2)=O(\log(N+2))$. A separate additive bound uses representative words.

The algorithm optimizes the unweighted additive metric objective and permits insertions anywhere. Small average distance allows arbitrarily many mutually distinct words even when no bounded representative cover satisfies the relative error test. The representative result applies without a distance bound. A PTAS on arbitrary inputs remains open.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Alignment algorithm](solve.py) · [Exact checks](check.py) · [Lean statements](lean/palomar/SparseSP/Solution.lean)

## Finding the important columns

For an input anchor, an optimal pair alignment of each row indicates regions where most rows copy the anchor. In the interior of each such region, a bounded displacement limits the possible substrings of nearby rows. A stretch with no short period can fix their positions. On a periodic stretch an entire clean period can move to another clean position without changing a row.

Only frequent deviations need guessing. A prefix dynamic program with a shared cost budget puts more weight on the frequencies still below target. Independent choices from its successive outputs have a controlled expected score, and conditional expectation makes the result deterministic.

For a different certificate, choose up to $h$ input words and minimize the sum $E$ of the distances to the nearest chosen word. Solving the replicated instance on the representative words and restoring the original rows gives additive error at most $2(k-1)E$ for $k$ rows. The guarantee gives a PTAS if, for each precision, a bounded $h$ suffices to make this allowance at most $\varepsilon$ times the sum of the optimal pair costs.

## Running the algorithms

The scripts use Python 3.10 or later. Supply ungapped strings. The gap is `-`. The default distance between distinct symbols is one. A `costs` object can supply an integral metric as nested dictionaries including the gap. The approximation algorithm accepts rational `epsilon`. Its enumeration can be expensive. It uses exact prefix optimization on small state spaces. The `representatives` option runs the separate cover algorithm.

```sh
echo '{"words":["aba","abb","aab","bab"],"epsilon":"1/3"}' | python3 -B solve.py
echo '{"words":["aba","abb","aab","bab"],"representatives":2}' | python3 -B solve.py
python3 -B check.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The checks compare the representative certificate to an independent alignment recurrence, the budget oracle to exhaustive script combinations, and conditional rounding to the exact mean over row choices. They test repeated letters, periodic chunks, empty words and nonuniform gap distances.

## Verification

Lean verifies the displacement and periodicity lemmas, preservation of a word by moving a clean period, copy and reassembly estimates, deficit potential, marginal score identities and final approximation bound. The manuscript constructs the alignment and sparse candidate set, supplies the guessing and budget algorithms, derives the hypotheses of the estimates and proves the running time.

The [Challenge](lean/palomar/SparseSP/Challenge.lean) contains independent statement placeholders for the [comparator](lean/palomar/SparseSP/comparator.json). The audit covers the library and Solution.

| Declaration in `SparseSPChallenge` | Manuscript |
|---|---|
| `reset` | Lemma 2, return to the reference position |
| `transfer` | Lemma 2, extending a period to the left |
| `extend_end` | Lemma 2, extending a period to the right |
| `slide` | Lemma 2, adjacent shortest periods |
| `run_period` | Lemma 2, period across a sequence of windows |
| `pack` | Lemma 2, moving a clean chunk |
| `bounds` | Section 5, bounds on symbol rewards |
| `identity` | Section 5, ordered pair bill |
| `ignore_base` | Lemma 5, base entries have zero reward |
| `volume` | Lemma 5, nonbase mass |
| `private_cost` | Lemma 5, rare insertion column |
| `product_gap` | Lemma 5, loss for one pair of symbols |
| `sum_pair` | Lemma 5, summing the entry bound |
| `lose` | Lemma 5, loss in one retained column |
| `mixture` | Section 5, expansion by rows |
| `remove_self` | Section 5, independent draws of a row |
| `increment` | Lemma 4, change of one squared deficit |
| `potential` | Lemma 4, aggregate potential |
| `target` | Lemma 4, frequency target after averaging |
| `round_one` | Theorem 1, conditional expectation for one row |
| `shared` | Lemma 2, cross cost through the anchor |
| `copies` | Lemma 2, choosing a common copy |
| `block` | Lemma 2, price of one interior |
| `reassemble` | Lemma 2, summing the changes |
| `normalize` | Lemma 2, score and anchor sum |
| `markers` | Lemma 2, a clean marker |
| `locations` | Lemma 2, union of dirty steps |
| `drop` | Lemma 5, discarded rewards |
| `compare` | Lemma 5, retained rewards |
| `scheme` | Theorem 1, approximation from the score estimates |
| `quantize` | Section 5, target and fit errors |
| `entries` | Lemma 3, total target units |
| `row_cover` | Corollary 6, representative certificate |
| `star` | Section 2, cost to the chosen anchor |
| `gap_period` | Lemma 2, unmarked interval |
| `slice` | Lemma 2, periodic row substring |
| `band` | Lemma 2, displacement at a cut |
| `positions` | Lemma 2, margins for dirty chunks |
| `outliers` | Lemma 2, exceptional rows |
| `guess` | Lemma 3, target budget in terms of pair cost |
