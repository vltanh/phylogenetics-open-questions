# Verification

The finite-set theorem `universal_criterion` assumes a partition witness for every distinct pair of restriction words and a topology pair realizing each partition witness set. For binary trees, applying four-way decisiveness to the agreeing scopes supplies the first hypothesis. A nearest-neighbor interchange around a four-part core supplies the second. The manuscript also supplies the cherry geometry, the source-restriction identities and the runtime bound.

The decoder checks exercise whole-source replacements, erasures, a structured majority error group and ambiguity at the sharp boundary. The independent checker calculates quartets from pairwise graph distances and constructs the correct source profiles from those signatures. It verifies refutation scores and both decoder rules on repeated and mixed scopes, including scopes on fewer than four taxa.

From the package directory, run:

```sh
sha256sum -c SHA256SUMS
python -B checks/verify.py
python -B checks/independent.py | diff - checks/independent-results.json
```

From the extracted standalone archive, run the pinned build and proof audit:

```sh
lake build
lake env lean Audit.lean
lake env lake comparator --config=palomar/RobustSupertree/comparator.json
```

The Comparator contract is the list of theorem names in `palomar/RobustSupertree/comparator.json`. Challenge proofs are exercises. The audited Solution and project proofs depend only on `propext`, `Classical.choice` and `Quot.sound`.
