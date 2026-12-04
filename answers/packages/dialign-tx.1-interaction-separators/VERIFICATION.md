# Verification

`python checks/verify.py` compares the width-based optimizer to exhaustive search over every fragment subset in 120 seeded synthetic libraries. The independent verifier contracts selected equality pairs, tests strict residue order by a directed acyclicity check, and checks same-row-pair overlap directly. The synthetic libraries include shifts, different fragment lengths and same-pair overlaps.

Additional cases verify the five-fragment higher-order conflict, a same-pair overlap forbidden even when an alignment realizes both fragments, a branching decomposition, and 80 fragments at trillion-spaced positions with maximum bag size five. The band tests also check every constraint scope, vertex occurrence contiguity and the stated bag bound.

The paper was built with Tectonic. The Palomar schema, statement mapping, pinned manifest and standalone archive were checked statically. Lean and Comparator were deferred. The manuscript assesses the mathematical objective, and the executable tests use synthetic libraries.
