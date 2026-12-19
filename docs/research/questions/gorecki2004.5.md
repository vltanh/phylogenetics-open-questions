# DLT on nonbinary gene and species branchings

[Question](../../../questions/gorecki2004.5.json) · [Górecki, Section 6, p. 324](https://doi.org/10.1145/974614.974656) · [Source formulation](../../../questions/gorecki2004.5.json)

The question asks for a reconciliation algorithm allowing nonbinary inputs on both sides. The [draft](../../../answers/packages/gorecki2004.5-soft-refinements/docs/paper.pdf) retains the supplied time-consistent transfer hypotheses. An unresolved species branching has one binary resolution shared across all copies. A simultaneous gene event allocates the children among ancestral copies, each with at most one departure through a given exit. Simultaneous species divergence incurs a loss per unused ordinary daughter of a departing copy. These choices specify the hard event model.

[The algorithm](../../../answers/packages/gorecki2004.5-soft-refinements/refine.py) minimizes over placements, unresolved gene branchings and shared host resolutions. The [checks](../../../answers/packages/gorecki2004.5-soft-refinements/verify.py) include the source example and comparisons with explicit scenarios. [Formal scope](../../../answers/packages/gorecki2004.5-soft-refinements/README.md) · [Claim](../../../relationships/gorecki2004.5--answer--gorecki2004.5-soft-refinements.json)
