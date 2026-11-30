# Manual review and verification record

Review date: **2026-11-29**. This is a research draft. **Lean compilation, a kernel axiom audit, and Comparator execution were not run.**

## Mathematical and model review

The authoring agent and coordinating agent reviewed the finite bounds, and two additional agents independently reviewed the counting arguments. The review checked these source-specific points:

- The counted objects are the original unlabelled directed multigraphs, represented by their arc-multiplicity matrices and quotiented by actual vertex isomorphism. Parallel arcs are retained; the root label is allowed to vary.
- The source degree and connectivity conditions imply that ordinary leaves cannot occur. The size identity and `n < 3k` bound are proved, justifying the finite sum used to define `g_k`.
- Every source graph admits outgoing-slot orderings. Rooted reachability makes the ordered graph rigid on vertices, so each ordered isomorphism class has exactly `n!` numerical labellings. The argument retains repeated targets in two slots.
- The upper bound counts actual port assignments with prescribed incoming capacities. An explicit realization as a bijection supplies the factorial bound; no configuration-counting conclusion is assumed as a hypothesis.
- The lower construction has two caterpillar stems and `k` hybrid sinks. Its degree conditions, acyclicity, and connectivity after each possible vertex deletion are proved.
- Any genuine isomorphism between constructed graphs induces a chain-preserving or chain-exchanging map and a sink permutation. The only attachment symmetries are the two terminal-tip choices. This gives at most eight permutation encodings per source isomorphism class.
- Transport between finite vertex universes preserves the literal graph-isomorphism quotient. The constructed graph's `3k-1` vertices place its class in the correct summand of `g_k`.

The resulting finite statements are `k! <= 8*g_k` for `k >= 2` and `g_k <= (256*k)^k` for `k >= 1`. All numbered manuscript statements match the corresponding library statements. The unnumbered logarithmic consequence uses Stirling in the paper and is explicitly outside the Lean targets. Review corrected the remaining asymptotic question to the stronger form `g_k = (c*k)^k * exp(o(k))`.

The paper credits tanglegram automorphism counting, configuration counting, and related network enumeration. Its source audit records the distinction from labelled one-component galled networks and from fixed-level asymptotics. The draft does not claim that related prior results could not be adapted or that historical novelty is certified.

## Checks actually run

The independent Python checker passed for all **872 permutations** with `2 <= k <= 6`. It checks the source axioms and uses generic directed multiplicity-matrix isomorphism, independently of the eight-variant decision rule. The constructed subfamily has **1, 2, 6, 23, 115** isomorphism classes in these sizes, with maximum fibre sizes **2, 4, 8, 8, 8**. These are not counts of all generators. Separate exhaustive enumeration of source matrices gives **g_1 = 1** and **g_2 = 4**.

An independent agent checked all **12** Challenge/Solution/library statement signatures, the exact copied definition block, the Comparator target list, and the absence of proof holes or additional axiom declarations in the library and Solution. The Challenge imports only Mathlib and contains exactly its 12 intentional submission holes.

The coordinating agent reran `python3 lean/scripts/check_package.py` successfully. The v0.4 metadata also passed a separate schema validation and target-signature audit. The dependency pins agree: Lean/Mathlib `v4.37.0-rc1`, with Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Comparator is configured to use Nanoda and permit only `propext`, `Classical.choice`, and `Quot.sound`; those are intended allowances, not a computed axiom report.

The manuscript was rendered with two LaTeX passes. All six pages were visually reviewed after correcting an overflowing declaration name. The final render has no overfull or underfull box warnings; equations, tables, and references are readable and unclipped.

These mathematical, source, finite-example, and static checks do not establish Lean elaboration, kernel acceptance, or computed transitive axiom dependencies. No external Palomar submission or acceptance is claimed.
