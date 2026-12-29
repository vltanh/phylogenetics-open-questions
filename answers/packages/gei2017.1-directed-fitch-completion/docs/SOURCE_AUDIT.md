# Source and model audit

[Geiß, Anders, Stadler, Wieseke and Hellmuth](https://doi.org/10.1007/s00285-018-1260-8) define directed xenology using a marked edge from the least common ancestor towards the target. Section 6, Problem 1 on page 1486 gives separate caps for removed vertices, deleted arcs and inserted arcs. Setting the vertex cap to zero leaves the same leaf set. A zero insertion cap gives deletion and a zero deletion cap gives addition. Missing arcs in the preorder include the diagonal. Loopless modification instances never pay for a diagonal entry. Theorem 3 supplies polynomial recognition.

[Hellmuth, Stadler and Thekkumpadan Puthiyaveedu](https://arxiv.org/abs/2306.06878) study partial specifications and optimization with confidence weights. The [journal article](https://doi.org/10.1007/s10878-026-01452-1) describes this setting in its abstract. Here the input is fully specified and each changed ordered entry costs one. The reductions establish hardness directly for those costs.

[Tournament feedback vertex set](https://theory.stanford.edu/~virgi/fvsapprox.pdf) supplies NP-completeness, APX-hardness and the conditional barrier below ratio two. The source complement of a feedback set is a transitive subtournament. A completion yields such a subset by reading the original vertices missed by an anchor of least outward cost. Its rank need not be provided to the extraction algorithm.

[Garey, Johnson and Stockmeyer](https://doi.org/10.1016/0304-3975(76)90059-1), Theorem 1.5, reduce Simple Max Cut to Simple Optimal Linear Arrangement. Their source positions start at one. Positions here start at zero, so differences are identical. Each edge is represented by opposite matrix entries and contributes its absolute length once. Helpers are present for every ordered pair, including diagonal pairs. This makes the sum of the first-endpoint position terms independent of the layout.

[Editing](../tournament-editing/docs/SOURCE_AUDIT.md) has its own threshold reduction for the sum of the two arc costs and for equal separate caps. A general pair of caps includes this equal-cap restriction.
