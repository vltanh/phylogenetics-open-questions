# The best refinement of a center-star alignment

**carrillo1988.5 · Literature and Claimed · verified artifact.** Carrillo and Lipman asked for inexpensive estimated alignment paths close to optimum. Gusfield's published metric center-star guarantee answers that request; Bafna, Lawler and Pevzner give stronger fixed-subset guarantees. This package supplies an exact optimization of the residual freedom after the center projections have been fixed. The unpublished extension remains **Claimed**. [Original, Sections 7–8](https://doi.org/10.1137/0148063) · [Gusfield](https://doi.org/10.1007/BF02460299) · [Bafna–Lawler–Pevzner](https://doi.org/10.1016/S0304-3975(97)00023-6)

For additive sum-of-pairs costs, refinements correspond exactly to independent insertion-slot alignments. Equal inserted words can be grouped with their multiplicities. The last-column recurrence gives a dynamic program on the distinct inserted words. Even one nonempty slot retains the general binary alignment optimization problem, under a ternary unit metric with a unique minimizing input center and unique optimal spokes. Metric refinements retain the center-star approximation guarantee and improve the Carrillo–Lipman allowances as their scores decrease. [Paper](docs/paper.pdf) · [Editable source](docs/paper.tex)

All **13 original Lean targets are proved**, with every original header preserved. The full pinned build, target audits, enforcing **457-declaration** library audit, and both NanoDa and Lean's default kernel pass. Proofs use the actual alignment columns, projections, pair paths, independent uniform representative choices, and delimiter gadget. [Audit and boundaries](docs/AUDIT.md) · [Machine receipt](checks/kernel-verification.json) · [Original fidelity](checks/target-fidelity.json)

The original Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Lake file and manifest are preserved. One bounds proof inside a definition uses explicit Nat lemmas to make the independent Challenge copy reproducible; a checked `rfl` bridge preserves every gadget value. Comparator's obsolete kernel configuration is updated to enable NanoDa. [Credits](docs/CREDITS.md)

The exact slot theorem assumes additive column costs; the approximation bound assumes a metric on letters and gaps. Affine-gap boundary interactions are outside that theorem. Source NP-hardness, complexity classes, score encodings and RAM operation counts remain manuscript/background arguments outside the 13 original targets. No publication-priority claim is made.

To reproduce:

```sh
python3 -B checks/verify.py
python3 -m pip install -r checks/requirements.txt
python3 checks/source_audit.py
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/OriginalModel.lean
python3 ../checks/route_check.py check ../docs/paper_routes.tsv
lake env lake comparator --config=palomar/StarRefinement/comparator.json
```

The independent full-grid oracle passes 250 duplicate-slot comparisons, 60 prescribed-star cases and 20 reductions. `python3 checks/package.py --check` checks the deterministic archive and every member byte. The 13 independent Challenge placeholders are intentional; Solution uses none.
