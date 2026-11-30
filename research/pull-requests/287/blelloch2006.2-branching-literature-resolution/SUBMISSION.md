# Palomar package

Project path:

`blelloch2006.2-branching-literature-resolution/lean`

Challenge and Solution namespace: `BranchingTradeoffChallenge`.
There are **11 targets**, all listed in
`lean/palomar/BranchingTradeoff/comparator.json` and the v0.4 metadata beside it.
`checks/theorem-map.json` supplies their paper correspondence.

This is a prepared submission package, not an externally submitted or accepted
one. Complete proof scripts have been source-reviewed but not compiled.

## Local preparation

```sh
python3 checks/verify.py
python3 checks/package.py --allow-missing-pdf
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
cd ..
python3 checks/package.py
```

The flag permits an explicitly incomplete source checkpoint before rendering;
the final archive is built without it. Archive timestamps are fixed, and the
SHA-256 file and per-file manifest are generated alongside the archive.

## Later kernel and comparator verification

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BranchingTradeoff/comparator.json
```

The comparator permits only `propext`, `Quot.sound`, and `Classical.choice`.
No additional mathematical axiom is introduced. Runtime axiom output is not
yet available. The Challenge imports only canonical pure definitions; its
intentional statement holes are separate from the proved library and Solution.

## Attribution and scope

The original question was resolved by Sridhar et al. (2007), not by this package.
The new draft analyzes a fully specified recurrence and its maximal envelope.
The original algorithm's correctness and input-size cost model are outside the
formal development. No phylogenetic worst-case lower bound is claimed.
