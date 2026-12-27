# Draft Lean alignment

The Lean draft uses lists of columns of optional symbols for the decoded lattice blocks. Each block's two choices project to the same word in each row. This holds because either parental alternative connects the same two lattice vertices. The pair projection drops double-gap columns. Affine costs charge the first one-sided gap in a run at the opening price and subsequent gaps at the extension price.

- child_preserves_rows and visibility_choice_independent state the shared-endpoint consequences from Sections 1 and 2.
- score_factorization and full_score_factorization state Lemma 1 for one pair and for their sum.
- frontier_continuation formalizes why the frontier state suffices in Theorem 2. frontier_width gives both bounds after a cut that follows a block.
- compose_assoc and chain_product_optimal give the max-plus composition and attained optimum of Theorem 3.

All eight proof bodies are unfinished. The proof of the computational recurrence, work and depth analysis, input path-to-block extraction, and worker program are in the manuscript and Python reference implementation. Lean compilation and Comparator execution were deferred.

The Palomar metadata was checked against the v0.4 schema at revision 99c678e569c7c4c0772db297c5ddd5e4c9b6322e. The schema SHA-256 is 25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce.
