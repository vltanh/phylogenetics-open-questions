# Draft Lean alignment

The draft works with the eight folded sign patterns, as in the paper. Both observed and model probabilities are functions of the folded pattern. The full symmetric lift divides each folded cell into two equal cells. The internal parameter is one minus fidelity. For positive empirical frequencies, a model assigning zero to a cell has log likelihood minus infinity, and the real-valued profile can be taken over parameter vectors giving strictly positive model probabilities.

- folded_inversion and same_triple_marginal encode the exact compression and lower-order blindness in Lemma 1.
- coherent_triple_inverse states the linear inverse in Lemma 2. Its formula ignores the diagonal, which is zero in the distance convention.
- local_profile states both cubic-error bounds of Theorem 3, with the finite product's supremum metric in place of the Euclidean norm. These norms are equivalent in eight dimensions.
- example_projection_certificate and identical_triples_different_winners state the arithmetic certificate and strict profiled ranking of Theorem 4. positive_count_tables states the integer consequence, using folded counts that one can lift to full symmetric counts of twice the sample size. The manuscript gives that count construction explicitly.

All seven proof bodies are unfinished. The likelihood expansion, compactness argument and empirical count construction are in the manuscript. Lean compilation and Comparator execution were deferred. Alignment was checked against the pinned Palomar v0.4 schema, revision 99c678e569c7c4c0772db297c5ddd5e4c9b6322e, SHA-256 25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce.
