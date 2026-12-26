# Distance trees from alignment-integrated PAM marginals

The [manuscript](docs/paper.pdf) addresses [zhu1998.1](../../../questions/zhu1998.1.json)
using a finite PAM distance posterior for each pair. Expected absolute
path error uses these marginal laws directly. A fixed-topology linear
program gives optimal edge lengths, and nearest-neighbor interchange
searches topology space. An example gives a resolved absolute-loss
decision even though the posterior mean distances form a star.

For a quartet, a finite linear program computes the extreme split
probabilities over all compatible joint laws supported on nonnegative
tree path distances. A smaller program matches the distributions of
opposite-pair sums. Its bounds are sharp when every combination of
positive-support distances satisfies the triangles. Otherwise the
smaller program gives outer bounds whenever a coherent law exists.

Run from this package directory.

```sh
python3 -m pip install -r checks/requirements.txt
python3 -B checks/trees.py checks/example.json
python3 -B checks/trees.py checks/example.json --full-quartet
python3 -B checks/verify.py
python3 -B checks/oracle.py
```

The input contains an ordered `taxa` list and `marginals` keyed by
zero-based pairs such as `"0,1"`. Each marginal gives `[distance, probability]`
entries, with decimal or rational strings accepted and total mass one.
Supply distances on a common scale. The implementation converts LP
coefficients to floating point. Its NNI result uses a numerical
comparison tolerance, and its quartet bounds and `null` feasibility
outcomes are numerical results. An unsupported positive-mass atom is
rejected before optimization. For a quartet, the scope field identifies
the coherence constraints used by the solver.

- [Lean and Comparator scope](LEAN.md)
- [Standalone archive](submission.zip) and [SHA-256](submission.sha256)
