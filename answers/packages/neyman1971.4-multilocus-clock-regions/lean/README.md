# ClockRegions

Run `lake build` and `lake env lean scripts/Audit.lean` from the Lake root with the toolchain and dependency revisions in this project. Run the local Comparator with [comparator.json](palomar/ClockRegions/comparator.json) and this checkout as the project root.

[Challenge](palomar/ClockRegions/Challenge.lean) imports the model definitions. Its placeholders specify the targets. [Solution](palomar/ClockRegions/Solution.lean) proves those statements using the library. The audit checks library and Solution dependencies for additional axioms.

Start with `joint_membership` and `joint_coverage` in Main for the projected confidence region. The general characterization is `metric_criterion` in MetricSpaceLaw. For the length condition see `narrow` and `long_coverage` in Precision, `ambiguity` in Mimic and `bounded_blocks` in Obstruction. See the manuscript and scope report in the package's `docs` directory.
