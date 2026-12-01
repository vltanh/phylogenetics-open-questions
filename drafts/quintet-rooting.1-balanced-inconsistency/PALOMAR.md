# Palomar submission package

Primary question: `quintet-rooting.1`.

| Item | Path |
| --- | --- |
| Project root | `quintet-rooting.1-balanced-inconsistency/lean` |
| Challenge | `palomar/QRInconsistency/Challenge.lean` |
| Solution | `palomar/QRInconsistency/Solution.lean` |
| Comparator | `palomar/QRInconsistency/comparator.json` |
| Metadata | `palomar/QRInconsistency/formalization.yaml` |
| Paper | `../docs/paper.pdf` |
| Source archive | `../submission.zip` |

The independent Challenge imports the canonical finite-experiment and score model modules, which contain only definitions and import Mathlib. Its 23 target statements match the Solution interfaces. The Solution imports the proof library, and every target is proved from the corresponding library declaration.

The pinned build, target axiom checks and both Comparator kernels passed. The full dependency audit checked 225 declarations. The package is ready for external submission and review.

The main paper's new numbered results are covered by the verified Lean proofs. Published MSC probabilities remain an explicitly cited model input. The separate asymptotic research note is outside the registered finite-theorem claim; its analytic probability formula is not a Palomar target.

After any edit, run `python3 checks/package.py` from the question directory, then `python3 checks/package.py --check`. The archive is deterministic and includes the pinned project, paper, all checks, metadata, license, and manifest.
