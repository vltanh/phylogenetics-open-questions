# Weighted Horton stream counts and phylogenetic balance

A linear combination of nonnegatively weighted stream counts is a binary balance index exactly when each pair of consecutive weights from order two onward has positive sum. The manuscript derives sharp fixed-size extrema, an algorithm for signed weights, and moment recurrences for Yule, PDA and uniform unordered shapes.

[Manuscript](docs/paper.pdf) · [Scope and verification](docs/REPORT.md) · [Lean proofs](lean/Horton/Main.lean)

```sh
python checks/horton.py
```

The exact arithmetic checks compare extrema and first and second moments with direct enumeration of unordered binary shapes. They also compare the extremizer uniqueness conditions across weight support patterns.

Lean proves the minimum leaf count for a given order and the failure of the leaf-to-cherry ratio and its negative as binary balance indices. The weighted classification, signed optimization and moment recurrences have manuscript proofs.
