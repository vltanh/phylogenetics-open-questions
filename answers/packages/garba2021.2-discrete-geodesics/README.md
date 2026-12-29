# Quantitative leaf-noise regularization

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The path certificate assumes a supplied path and length budget. Membership preservation is a separate target for the terminal-noise-stable leaf model. This approximates paths in the discrete leaf-law model. It does not establish existence of a length minimizer in either intrinsic metric.

**Partial. `garba2021.2`.** The discrete-model geodesic-existence question remains open.
The Gaussian case was answered by [Lueg et al. (2024)](https://doi.org/10.1112/jlms.12893).

For every number of taxa `N`, this package gives an explicit way to regularize a
finite-length CFN character-law path, including one that meets the coincident-taxon
boundary. Apply independent terminal noise with flip probability `sin(s)²`:

- The internal model stays the same; every terminal flip rate `u` becomes
  `u + sin(s)² − 2u sin(s)²`, still in `[0, 1/2]`.
- Every character probability on the regularized middle path is at least `sin(s)^(2N)`.
- Its Hellinger length does not increase.
- Two explicit bridges restore the original endpoints at total additional cost
  at most **`2√N s`**. In the Fisher–Rao normalization the additional cost is `4√N s`.

These estimates are proved using finite laws and bounds for **every** finite ordered
partition. They are uniform in the internal tree topology. They do not establish
attainment of the original intrinsic distance, a compact completion, or collision
avoidance by an actual minimizer.

## Deliverables

- [Paper](docs/paper.pdf) and [source](docs/paper.tex).
- [Lean project](lean/) and [independent targets](lean/palomar/CollisionRegularization/).
- [Family selection audit](docs/SELECTION.md), [literature and duplicate audit](docs/AUDIT.md), [next gate](docs/NEXT.md), and
  [verification record](checks/verification.json).
- [Exact rational regularizer](checks/regularize.py): applies terminal noise by
  binary-coordinate passes; no tree or geodesic optimization is hidden inside it.
- [Submission instructions](docs/SUBMISSION.md).

Standard data processing is credited; the proposed contribution
is the combined model-preserving path certificate and explicit probability/error bounds.

## Reproduce

```sh
python checks/verify.py
python checks/source_audit.py
python lean/scripts/sync_challenge.py --check
python checks/regularize.py checks/example.json --flip 1/100
```
Checks cover channel compositions, product rows, explicit CFN laws and partition certificates. Output probabilities and floors are rational. The displayed length bound uses floating-point arithmetic.

## Credits and license

Apache-2.0, as in
the repository [license](../../../LICENSE).
