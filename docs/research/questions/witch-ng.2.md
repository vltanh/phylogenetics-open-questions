# Choosing which WITCH-NG profiles to score

A word index selects the profiles with the best matching backbone rows. WITCH-NG scores just the selected pairs and can fall back to the full ensemble on weak matches. On generated fragments the restricted pipeline reduces wall time. At a query substitution probability of 0.15 with 63 profiles, a budget of 12 gives a median speedup of 2.81 times and query-pair F1 of 0.81306. The fallback gives a speedup of 2.26 times and F1 of 0.81518. Exhaustive scoring gives F1 of 0.81536. With fixed support counts, a sharp bound controls the loss in consensus score by the mass of missed hits.

Section 7 asks for a modification and a speed evaluation. The Rust patch routes queries before HMMER, uses the upstream scoring and alignment pipeline and measures complete add calls given the backbone and guide tree. The benchmark compares the speed and accuracy of fixed budgets and a fallback with exhaustive WITCH-NG. The claim concerns the measured synthetic workloads. Exact hit recovery, universal speedup and accuracy on biological data are outside it.

[Paper](../../../answers/packages/witch-ng.2-certified-selection/docs/paper.pdf) · [Proof map](../../../answers/packages/witch-ng.2-certified-selection/README.md)
