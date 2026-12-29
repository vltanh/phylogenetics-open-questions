# Mathematical scope

[The declaration map](docs/theorem-map.tsv) links each numbered result to its proof and exported statement. The [proof references](docs/paper_routes.tsv) describe dependencies among numbered results. The core definitions are in [Defs.lean](lean/CubeHMM/Defs.lean) and [BeamDefs.lean](lean/CubeHMM/BeamDefs.lean).

## Fitting and decoding

* [Envelope](lean/CubeHMM/Envelope.lean) gives additivity, nonnegative propagation, suffix bounds, the beam interval for arbitrary masks and exactness of full masks. Frames require real stochastic rows and pointwise emission bounds. Initial mass may be unnormalized.
* [Search](lean/CubeHMM/Search.lean) covers strict improvement, finite menus with different hidden state spaces, regret, sparse support, the cardinality of a single-bit frontier and conditional emission bounds.
* [Paths](lean/CubeHMM/Paths.lean) identifies full and retained forward scores with path sums. [Decoding](lean/CubeHMM/Decoding.lean) bounds every discarded path and certifies a maximum given a retained maximum. [Posterior](lean/CubeHMM/Posterior.lean) bounds the error for any statistic valued in $[0,1]$ when the retained likelihood is positive.
* [Backbone](lean/CubeHMM/Backbone.lean) proves monotonicity of pruning and bounds each switching by conditional message extrema. The finite channel and message assumptions are explicit. The numerical DNA example constructs these inputs in rational arithmetic.

The formal masks can be chosen after observing the data. The paper explains how to generate them, normalize posterior counts, propose parameters and recover a retained maximizing path. The implementation, its cost model, and the interpretation of the channels as substitution probabilities are outside the proof kernel. The formal sparse bound concerns visited states. It assumes that a support list is available. Seeding and envelope generation have their own costs. For an arbitrary normalized column model the bounds zero and one are valid and can be loose.

## Uniform aggregation

[Algebra](lean/CubeHMM/Algebra.lean), [Dynamics](lean/CubeHMM/Dynamics.lean), [Main](lean/CubeHMM/Main.lean) and [Diagnostic](lean/CubeHMM/Diagnostic.lean) cover the rate classifications, interior probes, per-source cancellation, coarsest quotients and a literal display obstruction. The explicit display uses labels $0,1,2,3$ for the manuscript's $1,2,3,4$. The graph drawing and temporal edge subdivision are interpreted in the manuscript. [Compiler](lean/CubeHMM/Compiler.lean) proves that repeated pairing computes equality of translation profiles. It works with arbitrary signatures.

The rational backward recurrence permits changing event weights and emissions at each site. [RealQuotient](lean/CubeHMM/RealQuotient.lean) pushes forward real event rows and proves likelihood preservation for sitewise strong lumpings with equal emissions. The classification concerns independently variable rates. Special parameter values or initial distributions can support additional reductions.
