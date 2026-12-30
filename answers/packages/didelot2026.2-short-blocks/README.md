# Separating import classes in a stationary branch model

[Paper](docs/paper.pdf) · [Source audit](SOURCE_AUDIT.md) · [Formalization map](docs/FORMALIZATION.md) · [Local verification](SUBMISSION.md)

[Didelot, Falush and Wilson](https://doi.org/10.64898/2026.11.04.764181) propose separating imported segments by divergence. The model chooses a low or high class at entry and retains it until exit. Both classes have the same probability of exit. Pooling them preserves the clonal versus imported transition law. Coincident class means give the original two-state likelihood.

## What a block law determines

Each length refers to the probability distribution of consecutive binary observations on a fixed branch. Entry, exit and low-class weight are strictly between zero and one. Denote the entry and exit probabilities by `a` and `b`.

| Information | Conclusion |
|---|---|
| Distinct ordered class means and `a+b ≠ 1` | Four symbols distinguish the fork from every two-state model. Five recover all fork parameters, including the clonal mean. |
| Known clonal mean distinct from both class means | Four symbols recover all parameters, including when `a+b = 1`. |
| Coincident class means or `a+b = 1` | A two-state model has the same word probabilities at every length. |
| Known probabilities `u > v` of the low class given within and outside origin | With identified low-class weight `w`, the within-population entry fraction is `(w-v)/(u-v)`. |
| Only the order of the calibration probabilities is known | Every fraction in `[0,1]` can give the same word law. |

The paper gives sharp length examples, a real source parameter inverse, a finite-prior likelihood comparison and sharp bounds under calibration bands. The inference target is a stationary probability law. A sample of the indicated length does not provide that law.

## Exact example

Run from this directory with Python 3.11 or later.

```sh
PYTHONPATH=code python3 -B - <<'PY'
from fractions import Fraction as F
from three_state import law, recover_star, star

parameters = F(1, 2), F(1, 3), F(1, 3)
means = F(1, 8), F(3, 8), F(1, 2)
model = *star(*parameters), means
assert recover_star(law(*model, 5)) == (parameters, means)
assert recover_star(law(*model, 4), means[0]) == (parameters, means)
PY
python3 -B checks/verify.py
```

The [reference calculation](code/three_state.py) takes exact rational tables. Its inverse rejects degenerate inputs, nonsquare rational discriminants and reconstructions that disagree with the supplied table. Use the fixed-centre option only when the centre differs from both class means. The [tests](checks/VERIFICATION.md) include exact arithmetic for the irrational counterexample by polynomial interpolation.
