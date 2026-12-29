# Reduction to rank aggregation

Fix the ordinary anchor O and the hybrid H. In a candidate with O inside the order, variable ports on opposite sides of O give the wrong middle letter for every input. Reading the right side followed by the reversed left side preserves the answer on each same-side pair. The repaired ranking therefore has Kendall cost at most the representative anchor score.

Let K be the clone size in Lemma 4. Each representative comparison has K² realizations on actual taxa. The remaining contribution lies in [0,K²), so integer division of the full cost by K² recovers the representative score for each candidate. For an optimal candidate the quotient equals the optimal Kemeny cost. Indeed, unfolding gives the lower bound, and putting O before an optimal ranking gives the upper bound. This argument requires no tie-breaking rule.

The [hardness theorem](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/rank_www10.html) applies to complete rankings. At least two variables ensure at least three ordinary ports. Smaller arithmetic instances in Lean require no graph interpretation.
