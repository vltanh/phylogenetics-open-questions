# Terminal gap preferences in a normalized statistical alignment prior

The alignment law weights each visible terminal gap run by a positive factor. A terminal run lies before the first match or after the last match. A match-free word counts each run once. With a finite normalizer and a symmetric base law, both endpoints of the tilted law have the same length marginal. That marginal supplies the normalization for compatible edge alignments on a tree using the same pair law on every branch. [Redelings and Suchard, Figure 3, Equation (10) and Remarks p. 416](https://doi.org/10.1080/10635150590947041).

The manuscript gives the finite-state recursion, exact normalizability interval for the positive symmetric three-state case, fixed-length traceback and a generating function for endpoint lengths. The executable checks compare exact rational forward masses, the resolvent, the sharp boundary and an edge orientation calculation on synthetic examples.

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Lean scope](docs/paper_routes.tsv) · [Standalone source](palomar-source.zip)

Run the following from the package root.

```sh
python checks/verify.py
python checks/independent.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The [Comparator configuration](lean/palomar/TerminalGapTilt/comparator.json) identifies the Challenge and the proved Solution. Use `python checks/package.py --check` in the repository package to verify the archive.
