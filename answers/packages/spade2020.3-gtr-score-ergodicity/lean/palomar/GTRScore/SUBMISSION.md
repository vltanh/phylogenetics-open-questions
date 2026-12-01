# Submission instructions

The project root is the enclosing `lean/` directory. The archive contains the full question directory, including the paper and provenance audit. The independent Comparator modules are `GTRScore.Challenge` and `GTRScore.Solution`, with namespace `GTRScoreChallenge`.

Run `lake build` and `lake env lean scripts/Audit.lean` before relying on the draft as kernel-verified. Comparator configuration is `palomar/GTRScore/comparator.json`. These executions have not been performed. The package has not been submitted to Palomar.

The 17 deliberate Challenge holes are specification placeholders. They are excluded from the development's zero-admission count. The Solution has no holes and imports the proof library; the Challenge imports only Mathlib and copies no proof-carrying structures.

The exact formal target is the four numbered deterministic certificate results in the paper. The model-level CTMC and likelihood interpretation, the spectral theorem application, and the external Jarner–Hansen Markov-chain result remain outside the formalized target. Catalogue status is Partial; scoped mathematical consequence is Claimed. See `VERIFICATION.md` and `formalization.yaml`.
