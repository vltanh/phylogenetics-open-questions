# Cycle-basis-free orientation

Research draft for [urata2026.3](../../../questions/urata2026.3.json).

The algorithm deletes bridges and enumerates reticulation locations in each remaining component according to its cycle rank. For any fixed polynomial-time membership test, this gives an exact FPT algorithm with the reticulation count and maximum cycle-basis length as parameters. The algorithm receives neither a cycle basis nor its length. Orientation parameterized by the total reticulation count is W[1]-complete for a fixed class with constraints across level-one cactus components.

- [Manuscript, TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Reference implementation](orientation.py) and [verification instructions](docs/VERIFICATION.md)
- [Lean proofs](lean/BridgeOrientation/Main.lean), [Palomar manifest](lean/palomar/BridgeOrientation/formalization.yaml), and [standalone archive](submission/palomar-submission.tar.gz)
- [Credits](docs/CREDITS.md)

The reference implementation uses numbered vertices and connected binary inputs without loops or parallel edges. It supplies a membership predicate for the constructed selector class.
