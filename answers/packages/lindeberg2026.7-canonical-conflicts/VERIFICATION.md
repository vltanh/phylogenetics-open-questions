# Verification

The solver annotates plus-closure derivations with supporting input edges, shrinks a designated bad-edge core and branches on omissions from that core. An independent checker saturates the closure rules, constructs the canonical quotient and checks its least common ancestors. It enumerates candidate subsets of small relations to compare the fixed and unrestricted optima. The regression fixtures cover the sharp family and a deletion that changes an equality requirement.

The Lean scope includes the greatest retained subrelation, existence of an inclusion-minimal core for a designated edge, conflict soundness, and exact branching under the budget. The LCA bridge uses Lindeberg et al., Proposition 28 and Theorem 31. The manuscript also proves the nonempty guarantee and the sharp gap construction.

```sh
python checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
```
