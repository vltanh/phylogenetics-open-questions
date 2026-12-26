# Affine indel parsimony cuts

The standalone archive contains the manuscript and formal scope in `docs/`, the synthetic exact checks in `checks/`, and the pinned Lean project. The library and Palomar Solution prove the directional opening identity, cut criteria and bounds, frontier lemmas, and repeated-column cost identity.

~~~sh
lake build
lake env lean scripts/Audit.lean
~~~
