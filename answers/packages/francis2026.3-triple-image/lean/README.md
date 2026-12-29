# TripleImage

The local statements formalize the consequences of the first two visibility-candidate rules, restoration of verified rows on replay, the ordering invariant in the display routine, and uniqueness of a donor arc given a singleton visibility class and one incoming arc. The proof that a valid lift forces a singleton visibility class and the full recognition theorem are in the manuscript.

Build and audit the Solution from this directory.

```sh
lake build
lake env lean scripts/Audit.lean
```
