import MSSPareto.Main

namespace MSSPareto

private theorem positive_three (u v w A B C : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : 0 < u+v+w)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    0 < u*A+v*B+w*C := by
  have nA := mul_nonneg hu (le_of_lt hA)
  have nB := mul_nonneg hv (le_of_lt hB)
  have nC := mul_nonneg hw (le_of_lt hC)
  by_cases pu : 0 < u
  · have p := mul_pos pu hA
    linarith
  by_cases pv : 0 < v
  · have p := mul_pos pv hB
    linarith
  have pw : 0 < w := by linarith
  have p := mul_pos pw hC
  linarith

private theorem pairing_nonnegative (x y z a b c : ℝ)
    (hc : (0 ≤ 2*x+y ∧ 0 ≤ 15*x+36*y+38*z ∧ 0 ≤ 50*x+44*y+57*z) ∨
      (0 ≤ 3*x+3*y+2*z ∧ 0 ≤ -2*x-y ∧ 0 ≤ 36*x+31*y+39*z))
    (hf : InCone a b c) : 0 ≤ a*x+b*y+c*z := by
  rcases hf with ⟨h1,h2,h3,h4⟩
  rcases hc with ⟨u,v,w⟩ | ⟨u,v,w⟩
  · have p := mul_nonneg u h1
    have q := mul_nonneg v h2
    have r := mul_nonneg w h4
    have identity : 95*(a*x+b*y+c*z) =
        5*(2*x+y)*f₁ a b c + (15*x+36*y+38*z)*f₂ a b c +
          (50*x+44*y+57*z)*f₄ a b c := by
      unfold f₁ f₂ f₄
      ring
    nlinarith
  · have p := mul_nonneg u h2
    have q := mul_nonneg v h3
    have r := mul_nonneg w h4
    have identity : 65*(a*x+b*y+c*z) =
        13*(3*x+3*y+2*z)*f₂ a b c + 5*(-2*x-y)*f₃ a b c +
          (36*x+31*y+39*z)*f₄ a b c := by
      unfold f₂ f₃ f₄
      ring
    nlinarith

private theorem pairing_positive (x y z a b c : ℝ)
    (hc : (0 ≤ 2*x+y ∧ 0 ≤ 15*x+36*y+38*z ∧ 0 ≤ 50*x+44*y+57*z ∧
        0 < (2*x+y)+(15*x+36*y+38*z)+(50*x+44*y+57*z)) ∨
      (0 ≤ 3*x+3*y+2*z ∧ 0 ≤ -2*x-y ∧ 0 ≤ 36*x+31*y+39*z ∧
        0 < (3*x+3*y+2*z)+(-2*x-y)+(36*x+31*y+39*z)))
    (hf : InsideCone a b c) : 0 < a*x+b*y+c*z := by
  rcases hf with ⟨h1,h2,h3,h4⟩
  rcases hc with ⟨u,v,w,s⟩ | ⟨u,v,w,s⟩
  · have p := positive_three (5*(2*x+y)) (15*x+36*y+38*z) (50*x+44*y+57*z)
      (f₁ a b c) (f₂ a b c) (f₄ a b c) (by linarith) v w
      (by linarith) h1 h2 h4
    have identity : 95*(a*x+b*y+c*z) =
        5*(2*x+y)*f₁ a b c + (15*x+36*y+38*z)*f₂ a b c +
          (50*x+44*y+57*z)*f₄ a b c := by
      unfold f₁ f₂ f₄
      ring
    nlinarith
  · have p := positive_three (13*(3*x+3*y+2*z)) (5*(-2*x-y)) (36*x+31*y+39*z)
      (f₂ a b c) (f₃ a b c) (f₄ a b c) (by linarith) (by linarith) w
      (by linarith) h2 h3 h4
    have identity : 65*(a*x+b*y+c*z) =
        13*(3*x+3*y+2*z)*f₂ a b c + 5*(-2*x-y)*f₃ a b c +
          (36*x+31*y+39*z)*f₄ a b c := by
      unfold f₂ f₃ f₄
      ring
    nlinarith

theorem weighted_difference (H : Family) (a b c : ℝ) :
    weightedScore a b c H - weightedScore a b c target =
      a*(deltaA H : ℝ)+b*(deltaB H : ℝ)+c*(deltaC H : ℝ) := by
  have hc := concrete_costs.1
  simp only [Prod.mk.inj_iff] at hc
  rcases hc with ⟨hA,hB,hC⟩
  simp only [weightedScore, hA, hB, hC, deltaA, deltaB, deltaC]
  push_cast
  ring

theorem weighted_sufficient (a b c : ℝ) (hf : InCone a b c) :
    IsMinimizer a b c := by
  intro t ht
  have cert := table_dual (clusters t) (candidate_covered t ht)
  have nonneg : 0 ≤ a*(deltaA (clusters t) : ℝ)+
      b*(deltaB (clusters t) : ℝ)+c*(deltaC (clusters t) : ℝ) := by
    apply pairing_nonnegative _ _ _ _ _ _ _ hf
    rcases cert with ⟨u,v,w,_⟩ | ⟨u,v,w,_⟩
    · left
      exact ⟨by exact_mod_cast u, by exact_mod_cast v, by exact_mod_cast w⟩
    · right
      exact ⟨by exact_mod_cast u, by exact_mod_cast v, by exact_mod_cast w⟩
  rw [← weighted_difference] at nonneg
  linarith

theorem weighted_strict_sufficient (a b c : ℝ) (hf : InsideCone a b c) :
    IsUniqueMinimizer a b c := by
  intro t ht hne
  have cert := table_dual (clusters t) (candidate_covered t ht)
  have pos : 0 < a*(deltaA (clusters t) : ℝ)+
      b*(deltaB (clusters t) : ℝ)+c*(deltaC (clusters t) : ℝ) := by
    apply pairing_positive _ _ _ _ _ _ _ hf
    rcases cert with ⟨u,v,w,s⟩ | ⟨u,v,w,s⟩
    · have sp := s hne
      left
      exact ⟨by exact_mod_cast u, by exact_mod_cast v, by exact_mod_cast w,
        by exact_mod_cast sp⟩
    · have sp := s hne
      right
      exact ⟨by exact_mod_cast u, by exact_mod_cast v, by exact_mod_cast w,
        by exact_mod_cast sp⟩
  rw [← weighted_difference] at pos
  linarith

theorem competitor_differences (a b c : ℝ) :
    weightedScore a b c (clusters inputC) - weightedScore a b c target = 2*f₁ a b c ∧
    weightedScore a b c (clusters rival) - weightedScore a b c target = 2*f₂ a b c ∧
    weightedScore a b c (clusters inputA) - weightedScore a b c target = 2*f₃ a b c ∧
    weightedScore a b c (clusters inputB) - weightedScore a b c target = 2*f₄ a b c := by
  have hc := concrete_costs
  simp only [Prod.mk.inj_iff] at hc
  rcases hc with ⟨⟨h1,h2,h3⟩,⟨h4,h5,h6⟩,⟨h7,h8,h9⟩,
    ⟨h10,h11,h12⟩,⟨h13,h14,h15⟩⟩
  simp only [weightedScore, h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
  norm_num [f₁,f₂,f₃,f₄]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem weighted_necessary (a b c : ℝ) (h : IsMinimizer a b c) : InCone a b c := by
  have hA := h inputA concrete_candidates.1
  have hB := h inputB concrete_candidates.2.1
  have hC := h inputC concrete_candidates.2.2.1
  have hR := h rival concrete_candidates.2.2.2.2
  rcases competitor_differences a b c with ⟨e1,e2,e3,e4⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem weighted_strict_necessary (a b c : ℝ) (h : IsUniqueMinimizer a b c) :
    InsideCone a b c := by
  have hA := h inputA concrete_candidates.1 competitors_distinct.1
  have hB := h inputB concrete_candidates.2.1 competitors_distinct.2.1
  have hC := h inputC concrete_candidates.2.2.1 competitors_distinct.2.2.1
  have hR := h rival concrete_candidates.2.2.2.2 competitors_distinct.2.2.2
  rcases competitor_differences a b c with ⟨e1,e2,e3,e4⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The four halfspaces describe the entire cone, including its boundary. -/
theorem exact_weight_cone (a b c : ℝ) : IsMinimizer a b c ↔ InCone a b c :=
  ⟨weighted_necessary a b c, weighted_sufficient a b c⟩

/-- Every boundary facet has an explicit tying tree; no additional constraint
is hidden among the other 2,747 topologies. -/
theorem exact_unique_weight_cone (a b c : ℝ) :
    IsUniqueMinimizer a b c ↔ InsideCone a b c :=
  ⟨weighted_strict_necessary a b c, weighted_strict_sufficient a b c⟩

theorem equal_weights_interior : InsideCone 1 1 1 := by
  norm_num [InsideCone, f₁,f₂,f₃,f₄]

end MSSPareto
