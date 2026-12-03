# Draft Lean and Palomar source

Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. Lean and Comparator compilation were deferred. All eight Solution proofs remain unfinished, and the definitions contain no placeholders or project axioms.

- The Lean definitions model a multiple alignment as a list of nonempty columns with finite labelled residues. Equation (1) and Theorem 1 have front-end score, pairing, projection and row-order targets.
- The graph target uses mutual reachability and an arbitrary feasible rank ordering. The actual connected-component and SCC algorithms, prefix decoding and operation counts remain manuscript arguments.
- The omission bound takes a supplied upper bound on discarded weights. The paper proves this bound by projection to row pairs. The formal target for monotonically fewer false predictions uses the two optimizer inequalities.
- The one-letter statement gives the exact AMAP term for an empirical posterior with common-column incidence flags. The full reduction and use of the external NP-hardness theorem remain manuscript arguments.

The Challenge, Solution, Comparator manifest and versioned metadata are in `lean/palomar/ExactAMA`. The standalone ZIP also carries the paper and exact reference checks.
