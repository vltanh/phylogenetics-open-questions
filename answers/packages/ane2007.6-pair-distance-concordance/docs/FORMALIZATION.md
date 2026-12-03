# Draft Lean alignment

The draft uses finite positions `Fin g` and finite topology labels. A prescribed topology marginal and distances between the first two distinct positions define the attainment problem. The occupancy probabilities range over integer counts totaling the cohort size.

- `occupancy_characterization`, `replacement_identity` and `extendible_characterization` state Theorem 1 and Equation (1).
- `positive_shell_bounds` states the two upper bounds in Equation (2). The manuscript supplies the balanced clique construction for attainability.
- `nearest_common_core` uses the split-set hypotheses from Theorem 2 to express why any common neighbor shares the one-edge contracted tree. The tree interpretation also uses the three resolutions of a degree-four vertex shown in the paper.
- `regular_triad_calibration` expresses the uniform marginal and distance histogram of the projectively consistent upper endpoint. The paper uses balanced integer counts for the finite endpoint.
- `component_evidence` states the component likelihood identity in Section 4. The sparse enumeration and posterior formulas are in the manuscript and implementation.

Seven proof bodies remain unfinished. Lean compilation and Comparator execution were deferred. The Palomar v0.4 metadata is checked against schema revision 99c678e569c7c4c0772db297c5ddd5e4c9b6322e, SHA-256 25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce.
