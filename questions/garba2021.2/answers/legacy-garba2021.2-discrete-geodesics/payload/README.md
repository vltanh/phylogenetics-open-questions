# Quantitative leaf-noise regularization

**Partial — `garba2021.2`.** The discrete-model geodesic-existence question remains open.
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

- [Paper source](docs/paper.tex) and [PDF](docs/paper.pdf): five numbered results with proofs.
- [Lean project](lean/): ordinary definitions, source proofs, and 23 independent
  [Palomar targets](lean/palomar/CollisionRegularization/).
- [Family selection audit](docs/SELECTION.md), [literature and duplicate audit](docs/AUDIT.md), [next gate](docs/NEXT.md), and
  [verification record](checks/verification.json).
- [Exact rational regularizer](checks/regularize.py): applies terminal noise by
  binary-coordinate passes; no tree or geodesic optimization is hidden inside it.
- [Submission instructions](docs/SUBMISSION.md).

**Lean is source-reviewed and uncompiled.** No kernel, Comparator, NanoDa or Palomar
execution is claimed. Standard data processing is credited; the proposed contribution
is the combined model-preserving path certificate and explicit probability/error bounds.

## Reproduce

```sh
python checks/verify.py
python checks/source_audit.py
python lean/scripts/sync_challenge.py --check
python checks/regularize.py checks/example.json --flip 1/100
```

Checks cover 324 exact scalar compositions, 496 product rows, 40 exact leaf-law
updates, 48 independently enumerated CFN quartets, 192 numerical channel/angle
checks and 75 numerical partition certificates. Exact rational output probabilities
and the floor are distinct from the CLI's non-certified floating-point display of
the length bound. The finite runs cross-check the proof; they do not prove its
unrestricted statements. The executable has no Lean refinement proof.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex derived the certificate, wrote the
paper and Lean draft, and performed mathematical, source and computational reviews.
No human line-by-line review or author endorsement is claimed. Apache-2.0, as in
the repository [license](../../docs/LICENSE).
