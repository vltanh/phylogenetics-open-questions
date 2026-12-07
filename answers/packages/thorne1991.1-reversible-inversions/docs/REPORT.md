# Verification scope

The manuscript constructs a reversible continuous-time model on abstract words and obtains countable-state nonexplosion and a killed length bound from a linear first-moment estimate. The word law supports both a weight-preserving alphabet involution and a Metropolis inversion rule for a general positive alphabet law. Symmetric substitution modifiers depend on the position and both endpoint words.

Lean verifies word-weight flux under insertion and substitution, involutive reversals and the two inversion flux rules, summation of paired event fluxes, and preservation of balance for restriction, uniformized steps and their powers. It also proves the finite probability partition bound for an event and its complement. The nonexplosion, convergence, mark projection and analytic uniformization tail are manuscript arguments.

The reference implementation computes exact rational enclosures for a synthetic geometric-rate family. The checks compare aggregate detailed balance across finite words, the multiplicity of distinct placements, a marked inversion with unchanged visible symbols, and independent one- and two-state calculations. No empirical calibration enters the proof or the executable checks.
