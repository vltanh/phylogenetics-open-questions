# Profile–profile alignment with exact affine gaps

The original request, `babappalign.4`, appears on p. 7 of Sinha's paper. Sinha's earlier PyPI 1.1.0 source distribution already implements the requested learned merge using scores between nongap column means. The catalogue records that separately. The [manuscript](docs/paper.pdf) adds a symmetric occupancy-weighted rule that recovers the later release's singleton score, an exact selective-scoring certificate, a real-arithmetic bound for the released scorer, and a projected gap-history example. [Source audit and checks](docs/RESEARCH.md)

The reference implementation is dependency-free Python 3.10+. Each entry is an immutable embedding vector or a gap. The scorer is a caller-supplied deterministic function of two pooled vectors. The implementation models finite numerical scores and gap rewards as rational values and returns the path, merged rows and optimal score.

```python
from src.profile_gotoh import Profile, align_profiles

left = Profile.from_rows([[(1,), None], [(2,), (3,)]])
right = Profile.from_rows([[(1,), (3,)]])
result = align_profiles(left, right, lambda x, y: 2 - abs(x[0] - y[0]), -4, -1)
print(result.score, result.path)
```

Run `python -B checks/verify.py` for exact checks. The examples and comparisons use synthetic vectors. Four Lean proofs remain unfinished. Lean, Comparator and NanoDa execution were deferred. [Standalone submission](SUBMISSION.md)
