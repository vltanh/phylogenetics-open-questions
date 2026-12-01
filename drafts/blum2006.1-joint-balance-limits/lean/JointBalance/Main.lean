module
public import JointBalance.Defs
public noncomputable section
open scoped BigOperators Classical
namespace JointBalance

theorem denominatorMeans (n : ℕ) (hn : 4 ≤ n) :
    expect n (sumT eligible) = (n : ℝ)/2-1 ∧ expect n (sumT wt) = (n : ℝ)/2-1 ∧
    expect n (sumT g1) = 0 ∧ expect n (sumT g2) = 0 := by
  sorry

theorem finiteCovariance (n : ℕ) (hn : 4 ≤ n) (i j : Fin 2) :
    cov n (sumT (rootG i)) (sumT (rootG j)) = rootV n i j +
      ∑ k ∈ Finset.Ico 4 n, 2*(n : ℝ)*rootV k i j/((k : ℝ)*(k+1)) := by
  sorry

theorem jointNormal : ∃ m : Mat, (∀ i j, m i j = m j i) ∧
    (∀ a : Vec, a ≠ 0 → 0 < quad m a) ∧
    (∀ a : Vec, normalCF (fun n t => dot a (vec n t)) (quad m a)) ∧
    (∀ i j, Filter.Tendsto (fun n => cov n (fun t => vec n t i) (fun t => vec n t j))
      Filter.atTop (nhds (m i j))) ∧
    m 1 1 = 55/27 - 16*Real.log 2/9 - zetaNat 2/3 ∧
    m 1 2 = 2*Real.log 2/9 - 7/54 + zetaNat 2/6 ∧
    m 2 2 = 74*Real.log 2/9 - 224/27 + 13*zetaNat 2/6 - zetaNat 3/2 := by
  sorry

theorem boundedContraction (f : Tree → ℝ) (leaf : f .leaf = 0)
    (bounded : ∃ c : ℝ, ∀ t, |f t| ≤ c) (v : ℝ)
    (limit : Filter.Tendsto (fun n => cov n (sumT f) (sumT f)/(n : ℝ)) Filter.atTop (nhds v)) :
    normalCF (scaledSum f) v ∧ ∃ c : ℝ, ∀ n, 0 < n →
      expect n (fun t => (scaledSum f n t)^4) ≤ c := by
  sorry

end JointBalance
