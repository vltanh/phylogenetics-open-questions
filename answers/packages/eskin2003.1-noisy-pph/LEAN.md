# Lean scope

[Construct](lean/EskinNoisyPPH/Construct.lean) constructs a single-event tree from the rooted pair tests. [TreeCompatibility](lean/EskinNoisyPPH/TreeCompatibility.lean) proves that a rooted perfect-phylogeny witness passes the pair tests. [Equivalence](lean/EskinNoisyPPH/Equivalence.lean) connects the tree normal form to the finite weighted clause objective and the optimality of a relaxed solution that passes all pairs.

[Witnesses](lean/EskinNoisyPPH/Witnesses.lean) verifies the placement charges and reduction to duplicated homozygous rows. [Anchors](lean/EskinNoisyPPH/Anchors.lean) proves the free-ancestry anchor equivalence.

The manuscript proves the full fixed-tree dynamic program, arithmetic complexity bounds and the complexity transfer from rooted minimum flip. The clause theorem concerns truth assignments, phase costs and tree witnesses. The executable checks exercise the RC2 interface.

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean`. The [Comparator configuration](lean/palomar/EskinNoisyPPH/comparator.json) selects the statement and proof exports.
