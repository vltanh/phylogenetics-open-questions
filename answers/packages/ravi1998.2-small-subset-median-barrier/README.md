# Sharp limits of small-set medians for tree alignment on stars

[Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

**Claimed for `ravi1998.2`.** Ravi and Kececioglu ask whether labeling internal vertices with Steiner sequences of triples can guarantee a uniform factor below two on arbitrary trees. The answer is negative for supplied metric scoring tables, even on stars whose observed words each have length one.

## Sharp bound

For a star with `n` leaves and subset limit `2 ≤ p < n`, the worst-case approximation supremum is

$$\min\{2-2/n,\,3-2p/n\}.$$

This value holds for the source rule choosing representatives, the pool of all tied medians of nonempty subsets of size at most `p`, and its closure under repeated medians of multisets of at most `p` available labels. With every tie available and positive optimum, the ratio is strictly below the bound for each instance. When `p` is fixed and `n` grows it approaches two in the example family. At `p = n` the full median is available.

## Example

```sh
python3 -B witness.py 8 3 99 --costs
python3 -B witness.py 4 3 20
```

The arguments are `n`, `p` and the integer scale `a > n`. The explicit output lists leaf words, symbols and a symmetric scoring matrix with the gap last. Each token such as `x0` or `z{0,1,2}` denotes one letter. Use `--costs` to obtain exact costs without constructing the table, which has a letter per `p`-subset.

For the first command the unrestricted center costs 800, the restricted center costs 1386, and the sharp bound is 7/4. Every nonempty sample of at most three candidate labels admits a candidate that strictly beats the hub on that sample. The hub is the unique best center for the full star.

The [Lean sources](lean/MedianBarrier.lean) cover the alignment metric on finite words, the finite bounds, the exact closure and integer witnesses. The [paper](docs/paper.tex) deduces the supremum and limiting statements. The alphabet and metric vary across instances. A fixed DNA alphabet and scoring rule lie outside this result.
