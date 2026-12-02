# Credit and verification

Joseph Felsenstein and Gary A. Churchill posed the saturation question in “Regional and Site-Specific Rates,” p. 100, Eqs. (31)–(32). The-Anh Vu-Le directed the research. OpenAI Codex checked the sources and drafted the mathematical arguments, code, manuscript and Lean sources. A separate Codex agent reviewed the forward, identifiability and separation proofs.

The draft Lean model uses the finite sum over hidden paths, the refresh-chain recursion, and the same rational and exponential links as the manuscript. Its two-tip observations use the explicit Jukes–Cantor mismatch formula. The block law uses `Fin (3 * periodMinusOne + 2 + 1)` for three periods of a design with `periodMinusOne + 1` phases. The unit-change, cap inversions, one-multiplier ambiguity and finite-law separations have named declarations. The operation count of the forward loop and the derivation of the pair kernel from Jukes–Cantor pruning are given in the manuscript.

The fourteen proofs in `lean/RateSaturation/Results.lean` are marked `sorry`. The Challenge has matching statements and the Solution forwards to the draft library. Lean compilation, kernel verification and Palomar submission are deferred.
