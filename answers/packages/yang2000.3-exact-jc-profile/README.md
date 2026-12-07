# Exact likelihood regions for JC69 clock triples

The classifier compares the star and resolved clock triples for a
nonempty count vector over the JC69 pattern classes. It reports ties
and whether the maximum is attained at finite branch lengths. For real
frequencies, a fixed-total slice has a threshold in the largest equal-pair count.
[Yang, §5(b)](https://doi.org/10.1098/rspb.2000.0974)

- [Manuscript](docs/paper.pdf), [TeX](docs/paper.tex) and [source comparison](docs/sources.md).
- [Exact classifier](checks/classify.py), [verification](checks/verify.py) and [replay results](checks/results.json).
- [Lean probability and threshold proofs](lean/ClockJC/Core.lean),
  [strict concavity](lean/ClockJC/Fiber.lean) and
  [star boundary proofs](lean/ClockJC/Boundary.lean).
- [Standalone source](palomar-source.zip) and [checksum](palomar-source.zip.sha256).

Use a Python environment with the pinned dependencies.

```sh
python -m pip install -r checks/requirements.txt
python checks/classify.py 48 1 0 0 151
python checks/verify.py
```

The inputs are the constant count, equal-pair counts in order 12, 23,
31, and the all-distinct count. The classifier distinguishes a strictly
better resolved supremum from its finite attainment.

Lean verifies the site probabilities, exact cherry comparison, strict
concavity in the outgroup attenuation, interior and saturated star
conditions, and the real-frequency threshold. The other edge maximizers,
resultant projection, candidate-list bound, and exact comparison algorithm
are manuscript results.
