# Quartet completion from local witnesses for missing supports

Research draft for **alon2014.4**, the missing-quartet extension question in
Alon, Snir and Yuster, *On the compatibility of quartet trees* (2014), Section 6,
p. 1506, [DOI](https://doi.org/10.1137/130941043).

## Result

For each missing four-set H, take the union N₂(H) of all missing supports
meeting H in at least two taxa. Suppose **N₂(H) omits a taxon for every H**.
On at least five taxa, compatibility is then equivalent to compatibility of
every three observed quartets, and the compatible binary tree is unique.

An exact **O(n⁵)** algorithm recognizes this support condition, reconstructs
the unique tree, or returns at most **three incompatible observed quartets
on at most six taxa**. The theorem strictly extends the earlier linear-hole
condition. It permits Θ(n⁴) holes, nonlinear patterns with no common omitted
taxon, and even connected overlap graphs spanning every taxon.

The original linear-hole theorem, the two-hole overlap-two counterexample,
and the m²-hole construction on 7m taxa remain included. The common-anchor
special case is established rooted-triple background; the new claim is the
general local-witness theorem. Classification of all missing patterns remains
open.

## Lean formalization

The proofs cover the [finite certificate checker](lean/LinearQuartets/Certificate.lean), [anchored six-taxon completion](lean/LinearQuartets/AnchorModels.lean), [arbitrary-size patching](lean/LinearQuartets/WitnessMain.lean), and [counterexample](lean/LinearQuartets/Counterexample.lean). The [manuscript](docs/paper.pdf) uses the classical graph representation of complete quartet tables and gives the reconstruction and rejection-extraction algorithms.

Run `lake build` from `lean/` with the pinned toolchain. Lean, NanoDa, and verified Con-Ron accepted all 20 targets. The [source archive](submission.zip) includes the manuscript, proofs and executable examples. [Formalization metadata](lean/palomar/LinearQuartets/formalization.yaml)

## Run the checks and solver

```sh
python -B checks/verify.py
python -B checks/verify_witness.py
python -B checks/solve.py examples/compatible-five.json
```

Taxa are numbered from zero. For sorted taxa a<b<c<d, digits 0, 1, and 2 encode ab|cd, ac|bd, and ad|bc. The [solver](checks/solve.py) reports a missing support that lacks a witness when the input falls outside the class. `checks/generate.py` and `checks/generate_anchors.py` reproduce the finite certificates.

The-Anh Vu-Le directed the research. OpenAI Codex developed the mathematics, Lean proofs, implementation and checks.
