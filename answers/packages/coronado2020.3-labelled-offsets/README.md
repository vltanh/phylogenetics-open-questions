# Leaf-labelled minimum-Colless counts at dyadic offsets

For $n=2^h+s$, the plane minimum-Colless count is $P_s(2^h,0)$, with $P_s$ a polynomial in the number of slots for each fixed offset. Multiplying by $n!/2^{n-1}$ gives the count on a fixed leaf-label set. The other coefficients of $P_s(2^h,z)$ count Colless half-excess among minimum-Sackin trees. [Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex)

The fixed-offset probability law converges with total variation bounded by the chance of repeated binary prefixes. The optimal mass is positive and equals one exactly for offsets at most three. At offset four the finite correction to $3/7$ is $4/[7(2^h-3)]$. [Proof and scope](docs/REPORT.md)

Coronado et al. give the labelled count at dyadic boundaries and ask for an all-size recurrence. Korea Superintelligence Labs gives the plane recurrence and derives the labelled recurrence in a public unrefereed manuscript. The fixed-offset polynomial gives a finite formula and a full excess spectrum. [Published question, Remark 3](https://doi.org/10.1007/s00285-020-01488-9) · [Online recurrence, v1](https://lean.up.railway.app/papers/colless-min-count-v1.pdf)

## Reproduction

Run from the package directory. The extracted archive has its Lake project at the root.

```sh
python -B checks/offset.py
python -B checks/review.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

Lean proves existence and uniqueness of the polynomial family, the offset degree bound, exact agreement with the slot-height recursion, and the finite collision and variation bounds at the stated scope. [Comparator](lean/palomar/LabelledColless/comparator.json)
