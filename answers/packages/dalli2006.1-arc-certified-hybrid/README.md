# Certified use of full-matrix pairwise arcs in StrAl profile merges

The pairwise solver obtains an optimal structural trace under the PMcomp objective on the supplied positive probabilities. The progressive solver maps its arcs to profile match cells and adds a reward for retaining both endpoints. An additive grid gives a certified interval for the fixed-profile objective. A grid with a live-arc mask gives the exact optimum when its width is within the specified cap.

```sh
python3 -B checks/demo.py checks/example.json
python3 -B checks/verify.py
```

The input uses zero-based arc endpoints and rational probabilities. The vector score follows StrAl Equation (1), with optional sequence information in paired regions and explicit occupancy-scaled affine gaps. Use `--lambda` to set the arc reward and `--width` to control the exact fallback. Historical StrAl integration and empirical performance remain open.

- [Paper](docs/paper.pdf), [TeX](docs/paper.tex) and [source audit](SOURCE_AUDIT.md)
- [Pair scoring](checks/pairwise.py), [profile solver](checks/hybrid.py) and [synthetic checks](checks/verify.py)
- [Lean proofs](lean/ArcCertified/Main.lean) and [archive](submission/palomar-submission.tar.gz)

Lean verifies comparison of positive factors, the endpoint certificate, and equality of future contributions for prefixes in the same grid state. The manuscript gives the pair and profile recurrences, progressive driver and complexity.
