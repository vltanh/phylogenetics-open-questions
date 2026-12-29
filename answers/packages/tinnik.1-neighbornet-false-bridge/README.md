# Recovering bridges from NANUQ distances and a false bridge at level 3

A positive-parameter binary level-3 species network has nonanomalous quartet laws but the 2007 Neighbor-Net recurrence with the specified tie convention and exact nonnegative least squares introduces a false bridge of weight $1/4$ on an open parameter set. The categorical NANUQ matrix itself determines all splits unanimously supported by their balanced quartets. A cut equality and polynomial search recover these splits and detect both false and missing bridges of any fitted contraction under faithful quartet classification.

[Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Statement map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

## Distance recovery

Pass a JSON square matrix with zero diagonal, using integers or rational strings. The [program](algorithm/recover.py) requires only the matrix and treats taxon 0 as the anchor.

```sh
python3 -B algorithm/recover.py < examples/witness.json
```

On the [example](examples/witness.json) the side away from the anchor is `[2,3,4,5]`. Its complement is the cherry `ab`. The fitted `ce` has a cut deficit of ten. The implementation uses exact simplex, suitable for small inputs. The polynomial bound in the paper uses polynomial-time LP feasibility.

## Interpretation

The counterexample concerns the stated deterministic recurrence. Recovery needs a complete distance table admitting the quartet representation. Its interpretation as the reduced unrooted tree of blobs requires bridge faithfulness, as specified in the paper. In the generic binary coalescent setting the sufficient conditions include agreement of restriction conventions and a larger distinct coordinate on resolved quartets for ordinary NANUQ. The conclusion about sampling assumes consistent classification.

Lean proves the finite graph and coalescent calculations, the canonical ordering trace, real projection uniqueness, decision margins, cut deficit and threshold, representation invariance, closure search, exact recovery from a feasible representation and the conditional contraction test. The paper gives the chronological interpretation, continuity, sampling argument, counting formulas, graph hypotheses and rational LP complexity. The alternate tie search and simplex implementation have separate exact tests.

TINNiK asks about contraction beyond level one. NANUQ supplies the distance and bridge interpretation. Bryant, Moulton and Spillner give the ordering recurrence. Frohn and colleagues characterize splits using anchored quarnets. Allman and colleagues identify the induced quartet types under generic coalescent parameters.
