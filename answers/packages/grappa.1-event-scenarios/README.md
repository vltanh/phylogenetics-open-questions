# Exact rearrangement scenarios with varying marker content

The five-event linear signed-word model answers a restricted form of `grappa.1`. The input is one signed word per extant taxon. The output includes a rooted binary topology, all ancestral words, and a minimum total count with an edit script on every edge. Fresh-family insertion, loss, tandem duplication, inversion and transposition are all enabled. The root and intermediate words may be empty.

Call `scenario(observed, budget, segment_loss=False)` in `src/scenario.py` for bounded search. The function returns the score, labelled tree and edge scripts or `None` if no history fits. `optimal_scenario` increases the budget to a proved upper bound. Runtime and memory depend strongly on the state count. Example and witness checks run with `python -B checks/verify.py`.

Three Lean proofs are unfinished. Lean and Comparator execution were deferred.
