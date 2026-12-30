# Scope of the oriented block model

The [proof map](FORMALIZATION.md) links the numbered statements to Lean.

The data are a distribution of pairs of finite words, including empty
words. The count prior is common and known, with positive chance of a
cycle. Block sizes have arbitrary positive integer laws. Branch
probabilities lie strictly between zero and one. All stationary letter
masses are positive. The full inverse requires dependence in the shared
letter pair of the generating model. A competing model may have any
valid emission table on the same alphabet.

The derivative restricts deletions to full ancestral blocks. No insertion
or deletion spans multiple opportunities. Individual realized events
can remain ambiguous. The inverse does not estimate an arbitrary count
prior. Length-only identification uses unequal survival with varying
deletion sizes, or a prescribed support separation.

Positive common clocks determine the ancestral fraction. A calibrated
statistic gives time and rates. The eigenmode identity is an explicit
hypothesis and the equal-input construction provides a concrete example.
The reversible obstruction treats countable state spaces. The event
recurrence uses multiplicities, including silent deletions. Consistency
assumes coordinatewise convergence to the true law on a compact
identified family. The sampling strong law, resource estimates and
Python examples lie outside the Lean statements.
