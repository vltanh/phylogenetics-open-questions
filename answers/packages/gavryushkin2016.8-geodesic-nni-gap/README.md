# When do Euclidean time-tree geodesics follow shortest NNI paths?

For binary endpoints, an interpolated flag of partition subspaces tests whether a Euclidean time-tree geodesic follows an ordinary rooted NNI path. Each change of binary topology must be a single interchange. A path that passes the test is unique, and its number of interchanges is at most $\binom{r+1}{2}$ for directed clade difference $r$. Opposite caterpillars with generic times realize $\binom{n-1}{2}$ interchanges at ordinary NNI distance $2n-5$.

## Testing a path

In `checks/gap.py`, `nni_itinerary` accepts sequences of mergers in increasing positive time order. Each merger specifies representatives of the two current blocks and a rational time. Labels start at zero. Run the example from `checks/`.

```python
from gap import nni_itinerary

a = [(0, 1, 1), (2, 3, 8), (0, 3, 9)]
b = [(0, 2, 1), (1, 3, 8), (0, 3, 9)]
result = nni_itinerary(a, b, compare=True)
assert result['shortest'] and result['nni_distance'] == 3
assert result['squared_distance'] == '128'
```

Setting the middle merger time to 2 at both endpoints makes the spectral chord leave tree space. The test then reports the failing prefix. Changing several clades at the same instant can also rule out an NNI itinerary even when the chord is attained. The optional `compare` search computes ordinary NNI distance on acceptance and can take exponential time.

## Reproduction

See the [paper](docs/paper.pdf), [proof scope](REVIEW.md), [statement map](checks/statement-map.json) and [sources](PRIOR_WORK.md). The source checks require PyYAML and jsonschema. Run from the package root.

```sh
python3 checks/gap.py 8
python3 lean/scripts/sync_targets.py --check
python3 checks/verify.py
python3 checks/build_archive.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/GeodesicNNIGap/comparator.json
```
