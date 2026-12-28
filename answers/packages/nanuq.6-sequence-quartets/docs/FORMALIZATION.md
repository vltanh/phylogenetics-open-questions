# Proof map

[Paper](paper.pdf) · [TeX](paper.tex) · [Statement table](theorem-map.tsv) · [Dependencies](paper_routes.tsv) · [Scope](REPORT.md) · [Checks](VERIFICATION.md)

The [statement table](theorem-map.tsv) maps theorem labels to declarations in the proof library and the independent interfaces. [Statements](../lean/SequenceQuartets/Statements.lean) imports the definition modules. [Challenge](../lean/palomar/SequenceQuartets/Challenge.lean) depends on those definitions. [Solution](../lean/palomar/SequenceQuartets/Solution.lean) uses the proofs from the [library](../lean/SequenceQuartets.lean). The imported [NANUQ source](https://github.com/formal-phylogenetics/lean4-nanuq/tree/77547226704aebc0654c8eb269e627c98b71276f) supplies graph definitions and the reconstruction results for Steps 3 to 5.

## Rooted pairs

* [GraphDefs](../lean/SequenceQuartets/GraphDefs.lean) defines display against one outsider, retention and class selection. [Anchor](../lean/SequenceQuartets/Anchor.lean) derives a pair dominated by an arc excluding a third taxon, using the blob structure of a non-tree quartet.
* [Quartet](../lean/SequenceQuartets/Quartet.lean) proves the parent-choice trace criterion and `quartet_display`. Its reverse construction uses the anchor for a common excluded outsider and laminarity within one choice. [Resolve](../lean/SequenceQuartets/Resolve.lean) proves cut uniqueness and exact class selection.
* [PipelineDefs](../lean/SequenceQuartets/PipelineDefs.lean) defines `Recovered`. [Pipeline](../lean/SequenceQuartets/Pipeline.lean) composes class correctness with exact distance, Neighbor-Net weights, existence of circular drawings and frontier correctness.

## Simultaneous accuracy

* [SignalDefs](../lean/SequenceQuartets/SignalDefs.lean) defines the single and double profiles, the point and bounds predicates and the set of admissible classes. [Tolerance](../lean/SequenceQuartets/Tolerance.lean) proves the predicates on each ordered triple. [Decode](../lean/SequenceQuartets/Decode.lean) contains both `bracket_to_quartet`, valid for any enclosing pair relations, and the pair-vector decoding theorems.
* [SampleDefs](../lean/SequenceQuartets/SampleDefs.lean) fixes weighted means, the effective variance scale and radius. [Sampling](../lean/SequenceQuartets/Sampling.lean) uses Mathlib's bounded sub-Gaussian estimate, independence and a union bound. [Calibration](../lean/SequenceQuartets/Calibration.lean) inverts the risk bound and proves simultaneous finite-sample guarantees. [Consistency](../lean/SequenceQuartets/Consistency.lean) proves eventual separation and the vanishing probability of pipeline failure.

## Aligned columns

* [MatrixDefs](../lean/SequenceQuartets/MatrixDefs.lean) defines the trace and cell channels. [Matrices](../lean/SequenceQuartets/Matrices.lean) applies the positive semidefinite trace criterion. [Mixture](../lean/SequenceQuartets/Mixture.lean) identifies the scaled-matrix tie and the only possible exceptional mixing weight.
* [AlignmentDefs](../lean/SequenceQuartets/AlignmentDefs.lean) defines weighted tables of independent random alignment blocks. [Alignment](../lean/SequenceQuartets/Alignment.lean) proves the required range, independence, measurability and mean identities. [Sequences](../lean/SequenceQuartets/Sequences.lean) proves coverage and consistency under the specified population laws.

## Polarized binary sites

* [MarkerDefs](../lean/SequenceQuartets/MarkerDefs.lean) specifies a column distribution over observed bits, latent masses, known error rates, the corrected score and marker margin. [Emission](../lean/SequenceQuartets/Emission.lean) proves normalization, score bounds and the conditional product identity.
* [Marker](../lean/SequenceQuartets/Marker.lean) derives the signal and its support criterion and embeds independent sites into the weighted observations. [MarkerInference](../lean/SequenceQuartets/MarkerInference.lean) proves simultaneous coverage, recovery at a positive margin and consistency directly from this column law.
