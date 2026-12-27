# Draft statement audit

The paper was compared with the Lean declarations in TerminalObservation/Main.lean. The formal model uses finite types for alphabets and states, options for gap symbols, finite sums over state transitions, and a countable sum over paths. Grid coordinates count letters produced so far. The paper numbers residues from one, and the Lean list access at h - 1 implements that convention. Positive-weight keep patterns are required to avoid true–false–true as a subsequence, which expresses contiguous retained intervals including empty intervals.

| Paper claim | Declaration | Draft state |
| --- | --- | --- |
| Theorem 1, summability of silent powers and characterization of the inverse | silent_closure | Proof unfinished |
| Theorem 1, existence and uniqueness on the grid, exact forward and backward likelihoods, event masses and posterior normalization | forward_backward | Proof unfinished |
| Theorem 1, number of grid cells in the complexity argument | grid_size | Proof body drafted |
| Proposition 2, explicit normalized source and crop channel and the two-point observed law | endpoint_observation | Proof unfinished |
| Proposition 2, equality of observed laws and the different posteriors | nonidentifiability | Proof body drafted |

The arithmetic and storage arguments are in the manuscript. The Lean draft states the grid cardinality and the mathematical recurrences without modeling the arithmetic-operation cost or extracting a rolling-row implementation. The matrix equations describe neighboring moves via a guard, and the Python calculation visits only those neighbors. The worked example uses Bool for the two letters.

The exact Python checks compared 2,025 examples, including zero-likelihood pairs and empty observed strings, to independent full-path and crop enumeration. Ten additional observations checked geometric silent loops and an impossible outcome. The counterexample was evaluated through the general recurrence. These checks did not elaborate Lean declarations. Compilation, Comparator execution and Palomar preflight are deferred.
