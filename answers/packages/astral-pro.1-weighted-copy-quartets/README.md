# Normalized weighted copy quartets

The score integrates independent copy choices from each represented species and supports optional branch weights and pendant attenuation. A species set with a missing species contributes zero. Each represented set contributes at most one unit of mass per family. An optional whole-family cap changes the coverage weighting.

After $O(N\log N)$ preprocessing, a candidate tripartition on an $N$-vertex gene tree takes $O(N)$ arithmetic operations. Species-specific virtual trees remove pairs of copies with the same species label. With uniform copy weights and unit edge weights, the score equals the conditional expectation of the ASTRAL-one subsampling score. A family with supplied tags exhibits a different ranking from the ASTRAL-Pro per-locus score.

The [manuscript](docs/paper.pdf) gives the algorithm, complexity, ranking example and DLCoal scope. Lean proves the algebraic identities for distinct arms, off-path totals and cross-branch products in [Solution.lean](lean/palomar/WeightedCopyQuartets/Solution.lean). Run `python -B checks/verify.py` for direct-enumeration comparisons and see [archive instructions](SUBMISSION.md) for the pinned source bundle.

The source question and tagged score are due to Zhang, Rabiee, Sayyari and Mirarab. Zhang and Mirarab developed the single-copy weighting scheme, and Markin and Eulenstein proved the DLCoal subsampling theorem.
