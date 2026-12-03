import BHRate.Defs

open scoped BigOperators
open Classical

noncomputable section

namespace BHRate

theorem effectiveMarginals_and_reverse {q : ℕ} (e : Edge q)
    (he : e.IsPositive) (r : ℕ) :
    (∀ a, ∑ b, e.effectiveJoint r a b = e.left a) ∧
    (∀ b, ∑ a, e.effectiveJoint r a b = e.right b) ∧
    e.flip.effectiveJoint r = (e.effectiveJoint r).transpose := by
  sorry

theorem effectiveJoint_zero {q : ℕ} (e : Edge q) (he : e.IsPositive) :
    e.effectiveJoint 0 = e.joint := by
  sorry

theorem standardized_odd_power {q : ℕ} (e : Edge q) (he : e.IsPositive) (r : ℕ) :
    e.standardized (e.effectiveJoint r) =
      (e.standardized e.joint * (e.standardized e.joint).transpose)^r *
        e.standardized e.joint := by
  sorry

theorem expected_microchanges {q : ℕ} (e : Edge q) (he : e.IsPositive) (r : ℕ) :
    e.expectedChanges (2*r+1) =
      ((2*r+1 : ℕ) : ℝ) * (1 - ∑ a, e.joint a a) := by
  sorry

theorem microstep_adjoint_entry {q : ℕ} (pre step post xi : Table q)
    (h : ∀ a b, 0 < (pre * step * post) a b) (x y : State q) :
    adjointCounts pre step post (endpointRatio xi (pre * step * post)) x y =
      ∑ a, ∑ b, xi a b * (pre a x * step x y * post y b) / (pre * step * post) a b := by
  sorry

theorem assignment_maximizes_linear_score {n q : ℕ} (T : TreeTables n q)
    (g : Vertex n → State q → ℝ) (h : Vertex n → Table q) :
    ∃ x : Vertex n → State q,
      ∀ U : TreeTables n q, U.parent = T.parent → U.marginalLaw →
        linearScore U g h ≤ linearScore (T.assignment x) g h := by
  sorry

theorem auxiliary_directional_derivative {n q : ℕ} (T U : TreeTables n q)
    (hmu : ∀ v a, 0 < T.mu v a) (hjoint : ∀ v a b, 0 < T.joint v a b)
    (root : State q → ℝ) (depart : Vertex n → State q → ℝ)
    (count : Vertex n → Table q) :
    let g := fun v a => ((if v = 0 then root a else 0) - depart v a) / T.mu v a
    let h := fun v a b => count v a b / T.joint v a b
    HasDerivAt (fun t : ℝ => completeAux (T.interpolate U t) root depart count)
      (linearScore U g h - linearScore T g h) 0 := by
  sorry

end BHRate
