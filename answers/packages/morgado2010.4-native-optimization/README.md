# Native optimization modulo theories and the quartet objective

Morgado and Marques-Silva study agreement of an unrooted binary tree with a complete table of quartet reports. Their integer encoding uses hard rank domains, strict ultrametricity on distinct triples and a conditional integer indicator qᵢ of agreement on each report. Equation (24) makes qᵢ=1 a soft formula of unit weight. The paper tests MaxSMT with Yices and bounded satisfiability with Z3. [Source, §§5 and 6, pp. 376–385](https://doi.org/10.3233/FI-2010-311)

Bjørner, Phan and Fleckenstein implement νZ as the optimization extension of Z3. The interface accepts linear objectives and weighted soft formulas together with hard constraints. This supplies the native optimizer requested in `morgado2010.4`. [Solver paper, §§1 and 2, pp. 194–199](https://doi.org/10.1007/978-3-662-46681-0_14) · [Publication record](https://orbit.dtu.dk/en/publications/vz-an-optimizing-smt-solver/)

For `morgado2010.2`, submit the original hard constraints and all unit soft tests in the same objective group. On N reports a model that loses k units realizes exactly N−k agreements. A certified minimizer therefore maximizes agreement, preserving all optimal ties. This correspondence leaves comparative performance undetermined.

The [draft and matched experiment](../morgado2010.2-quartet-packing/README.md) treat conflict cuts, anchored triples and generated benchmarks separately from the published solver. The shared Lean project checks the rank interpretation in [Ranks](../morgado2010.2-quartet-packing/lean/QuartetPack/Ranks.lean) and the unit-cost identity in [Packing](../morgado2010.2-quartet-packing/lean/QuartetPack/Packing.lean). The published software and its execution lie outside the formal statements.
