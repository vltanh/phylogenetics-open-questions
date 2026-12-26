# Parsimony and clade support

[Bininda-Emonds](https://doi.org/10.1090/dimacs/061/16), Section 4, page 240, asks how clades in an MRP supertree relate to the input trees. [Goloboff](https://doi.org/10.1111/j.1096-0031.2005.00064.x) analyzes minority groups. [Wilkinson et al.](https://doi.org/10.1080/10635150701245370) and [Fischer and Hendriksen](https://doi.org/10.1016/j.dam.2025.02.007) discuss consensus properties.

For fully sampled source trees with only cherries as proper nonsingleton clades, each source character has exactly two positive taxa. Its one-change realization requires precisely their pair as a cluster. Aggregating these savings reduces the optimization to [maximum-weight matching](https://doi.org/10.1145/6462.6502). A source clade of larger size need not have a two-change realization. Missing states can change which subsets a single change can represent, so the pair formula does not cover those inputs.
