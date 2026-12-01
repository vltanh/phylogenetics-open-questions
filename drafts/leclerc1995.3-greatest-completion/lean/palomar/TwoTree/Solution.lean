module

public import TwoTree.Main

@[expose] public section

namespace TwoTreeChallenge
open TwoTree

/-- Lemma 1. -/
theorem triangle_step {n} (p : Basis n) (hp : p.valid) {a b i : Taxa n}
    (edge : p.edge a b) (ha : a ≠ i) (hb : b ≠ i) (l r : ℝ) :
    (p.grow a b l r).fit none (some i) =
      max (l + p.fit b i) (r + p.fit a i) - p.fit a b := by
  exact TwoTree.triangle_step p hp edge ha hb l r

/-- Theorem 1. -/
theorem greatest_fit {n} (p : Basis n) (hp : p.valid) :
    IsGreatest {d : Table (Taxa n) | TreeFn d ∧ p.agrees d} p.fit := by
  exact TwoTree.greatest_fit p hp

/-- Corollary 2. -/
theorem unique_optimizer {n} (p : Basis n) (hp : p.valid)
    (score : Table (Taxa n) → ℝ) (hs : StrictMono score)
    {d : Table (Taxa n)} (hd : TreeFn d) (he : p.agrees d) :
    score d ≤ score p.fit ∧ (score d = score p.fit ↔ d = p.fit) := by
  exact TwoTree.unique_optimizer p hp score hs hd he

/-- Corollary 2, weighted version. -/
theorem weighted_optimizer {n} (p : Basis n) (hp : p.valid)
    (w : Table (Taxa n)) (hw : ∀ i j, 0 < w i j)
    {d : Table (Taxa n)} (hd : TreeFn d) (he : p.agrees d) :
    total w d ≤ total w p.fit ∧ (total w d = total w p.fit ↔ d = p.fit) := by
  exact TwoTree.weighted_optimizer p hp w hw hd he

/-- Corollary 3. -/
theorem lower_bounds_iff {n} (p : Basis n) (hp : p.valid) (lower : Table (Taxa n)) :
    (∃ d, TreeFn d ∧ p.agrees d ∧ lower ≤ d) ↔ lower ≤ p.fit := by
  exact TwoTree.lower_bounds_iff p hp lower

/-- Corollary 4. -/
theorem uniform_certificate {n} (p : Basis n) (hp : p.valid) (obs : Table (Taxa n))
    (R : ℝ) (hfit : ∀ i j, |obs i j - p.fit i j| ≤ R)
    (a b : Taxa n) (hw : obs a b - p.fit a b = R) :
    IsLeast {r : ℝ | ∃ d, TreeFn d ∧ p.agrees d ∧ ∀ i j, |obs i j - d i j| ≤ r} R := by
  exact TwoTree.uniform_certificate p hp obs R hfit a b hw

/-- Proposition 5(a). -/
theorem path_endpoint (n) :
    (pathBasis n).fit (lastVertex n) (firstVertex n) = (n : ℝ) + 1 ∧
    (pathBasis n).fit (prevVertex n) (firstVertex n) = n := by
  exact TwoTree.path_endpoint n

/-- Proposition 5(b). -/
theorem truncated_properties (i j k : ℕ) :
    truncated i j = truncated j i ∧ (truncated i j = 0 ↔ i = j) ∧
    truncated i j ≤ truncated i k + truncated k j ∧ truncated i j ≤ 2 ∧
    (truncated i j = 1 ↔ i+1 = j ∨ j+1 = i) := by
  exact TwoTree.truncated_properties i j k

/-- Proposition 5(b), measurements. -/
theorem path_samples (n) :
    (pathBasis n).agrees (fun i j => (truncated (label i) (label j) : ℝ)) := by
  exact TwoTree.path_samples n

/-- Proposition 5(b), MST certificate. -/
theorem path_cost (S : Finset (ℕ × ℕ)) (ho : ∀ q ∈ S, q.1 < q.2) :
    S.card ≤ ∑ q ∈ S, truncated q.1 q.2 ∧
    ((∑ q ∈ S, truncated q.1 q.2) = S.card ↔ ∀ q ∈ S, q.1 + 1 = q.2) := by
  exact TwoTree.path_cost S ho

/-- Proposition 5(b), unique minimum. -/
theorem unique_path_edges (n : ℕ) :
    (consecutiveEdges n).card = n ∧
    (∑ q ∈ consecutiveEdges n, truncated q.1 q.2) = n ∧
    ∀ S : Finset (ℕ × ℕ), S.card = n → (∀ q ∈ S, q.1 < q.2 ∧ q.2 ≤ n) →
      n ≤ ∑ q ∈ S, truncated q.1 q.2 ∧
      ((∑ q ∈ S, truncated q.1 q.2) = n ↔ S = consecutiveEdges n) := by
  exact TwoTree.unique_path_edges n

/-- Proposition 5(c). -/
theorem path_overshoot (m : ℕ) :
    (pathBasis (m+1)).fit (lastVertex (m+1)) (firstVertex (m+1)) -
      (truncated 0 (m+2) : ℝ) = m := by
  exact TwoTree.path_overshoot m

end TwoTreeChallenge
