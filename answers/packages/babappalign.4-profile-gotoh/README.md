# Confidence-weighted profile alignment with exact affine gaps

A symmetric product of column occupancy confidences preserves BABAPPAlign v1.4.0's profile-sequence score on a singleton. The [manuscript](docs/paper.pdf) proves exact affine optimization for fixed profile scores, a selective-scoring certificate, a bound for the real-valued network tail, and the need for additional state when scoring projected row-pair gaps. The [source review](docs/RESEARCH.md) identifies the PyPI profile-profile merge and the specific confidence and scorer code.

The dependency-free Python reference accepts deterministic scores on fixed embedding vectors and uses exact rational arithmetic. It returns the optimal path, score and merged profile.

```python
from src.profile_gotoh import Profile, align_profiles

left = Profile.from_rows([[(1,), None], [(2,), (3,)]])
right = Profile.from_rows([[(1,), (3,)]])
result = align_profiles(left, right, lambda x, y: 2 - abs(x[0] - y[0]), -4, -1)
print(result.score, result.path)
```

Run `python -B checks/verify.py` for the exact synthetic checks. The Lean project proves singleton scaling, affine table optimality and reachability, the score-equality certificate and the projected gap witness. [Lean and archive replay](SUBMISSION.md)

The-Anh Vu-Le directed the research, with help from OpenAI Codex.
