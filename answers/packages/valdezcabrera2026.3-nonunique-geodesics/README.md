# Positive-measure nonuniqueness of Towering geodesics

This draft answers [valdezcabrera2026.3](../../../questions/valdezcabrera2026.3.json) for measures on the whole Towering space with densities on its leaf-set levels. For any universe with at least five taxa, it gives a nonempty open set of endpoint pairs in adjacent BHV orthants, each connected by a continuum of distinct shortest paths.

The retained trees differ by one NNI. One additional leaf is attached on the central edge at the upper endpoint. At the lower endpoint it has a zero-length sprout with two internal lengths whose joint norm is fixed. Varying the direction of those lengths changes the path on an interval with positive pendant lengths. A 1-Lipschitz radial restriction together with the pendant coordinates gives a sharp distance bound for the full Towering quotient.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit and exact scope](docs/RESEARCH.md)
- [Witness generator](src/towering_paths.py) and [exact checks](checks/verify.py)
- [Pinned standalone Palomar package](SUBMISSION.md)

Run `python -B checks/verify.py`. The standard-library checker verifies exact segment lengths, compatible full splits within each phase, restricted lower coordinates, and distinct rational directions for universes with 5–15 labels. The paper handles the full continuous direction interval and the positive-probability conclusion. The open family lies in a product of different leaf-set levels. Generic uniqueness for measures supported on only the full leaf-set level remains open here.

María A. Valdez-Cabrera and Amy D. Willis defined Towering space and posed the conjecture. Louis J. Billera, Susan P. Holmes and Karen Vogtmann developed the underlying BHV geometry. The-Anh Vu-Le directed the draft. OpenAI Codex drafted the proof, checks and Lean statements. Four local Lean proofs remain unfinished, and Lean, Comparator and NanoDa were deferred.
