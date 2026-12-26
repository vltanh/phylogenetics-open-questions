# Verification

Run `python -B checks/verify.py` from this directory. The exact checks
cover normalized tree emissions, multitrack and right-linear parsing,
nested probability enclosures, latent event-count derivatives, and
a likelihood-monotone endpoint EM update. [Recorded output](checks/results.json)

Run `lake build` from `lean` with its pinned toolchain and
`lake env lean scripts/Audit.lean` to inspect transitive axioms.
The Comparator names the theorem interfaces for the nullable system,
same-span solve, marked series derivative and likelihood inequality.
[Lean proofs](lean/PhyloGrammar/Main.lean) · [Comparator](lean/palomar/PhyloGrammar/comparator.json)

The manuscript derives the inside recurrence from the projected
derivations and establishes the branch-emission model, grammar-specific
summability and arithmetic bounds. [Manuscript](docs/paper.pdf)
