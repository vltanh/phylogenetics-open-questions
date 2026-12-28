import CentroidSOCP.Geometry

noncomputable section
open scoped BigOperators

namespace CentroidSOCP

section Projection
variable {E : Type*} [Fintype E] [DecidableEq E] {C : E → E → Prop}

theorem restrict_admissible (U : Finset E) {x : E → ℝ} (hx : Admissible C x) :
    Admissible C (restrict U x) := by
  constructor
  · intro e
    by_cases he : e ∈ U <;> simp [restrict, he, hx.1 e]
  · intro e f he hf
    have hxe : x e ≠ 0 := by
      intro hz
      apply he
      simp [restrict, hz]
    have hxf : x f ≠ 0 := by
      intro hz
      apply hf
      simp [restrict, hz]
    exact hx.2 e f hxe hxf

theorem restrict_sameOrthant (U : Finset E) {x y : E → ℝ} (h : SameOrthant C x y) :
    SameOrthant C (restrict U x) (restrict U y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    by_cases he : e ∈ U <;> simp [restrict, he, h.1 e]
  · intro e
    by_cases he : e ∈ U <;> simp [restrict, he, h.2.1 e]
  · intro e f he hf
    apply h.2.2 e f
    · by_contra hn
      simp only [not_or, not_not] at hn
      simpa [restrict, hn.1, hn.2] using he
    · by_contra hn
      simp only [not_or, not_not] at hn
      simpa [restrict, hn.1, hn.2] using hf

theorem restrict_sub (U : Finset E) (x y : E → ℝ) :
    restrict U (x - y) = restrict U x - restrict U y := by
  funext e
  by_cases he : e ∈ U <;> simp [restrict, he]

theorem restrict_l2_le (U : Finset E) (x : E → ℝ) : l2 (restrict U x) ≤ l2 x := by
  apply (sq_le_sq₀ (l2_nonneg _) (l2_nonneg _)).mp
  rw [l2_sq, l2_sq]
  apply Finset.sum_le_sum
  intro e _
  by_cases he : e ∈ U
  · simp [restrict, he]
  · simpa [restrict, he] using sq_nonneg (x e)

def projectChain (U : Finset E) : {x y : E → ℝ} → Chain C x y →
    Chain C (restrict U x) (restrict U y)
  | _, _, .nil x => .nil (restrict U x)
  | _, _, .cons h p => .cons (restrict_sameOrthant U h) (projectChain U p)

theorem projectChain_length (U : Finset E) {x y : E → ℝ} (p : Chain C x y) :
    (projectChain U p).length ≤ p.length := by
  induction p with
  | nil => exact le_rfl
  | @cons x y z h p ih =>
      change l2 (restrict U x - restrict U y) + (projectChain U p).length ≤
        l2 (x - y) + p.length
      rw [← restrict_sub]
      exact add_le_add (restrict_l2_le U (x - y)) ih

/-- Deleting any fixed set of coordinates contracts the actual intrinsic
orthant metric, not only the ambient Euclidean norm. -/
theorem restriction_contraction (U : Finset E) {x y : E → ℝ}
    (hx : Admissible C x) (hy : Admissible C y) :
    intrinsicDistance C (restrict U x) (restrict U y) ≤ intrinsicDistance C x y := by
  apply le_csInf (s := {r : ℝ | ∃ p : Chain C x y, p.length = r})
    ⟨(coneChain hx hy).length, coneChain hx hy, rfl⟩
  rintro r ⟨p, rfl⟩
  exact (intrinsic_le_chain (projectChain U p)).trans (projectChain_length U p)

theorem restrict_supported (U : Finset E) (x : E → ℝ) : Supported U (restrict U x) := by
  intro e he
  simp [restrict, he]

theorem restrict_eq_of_supported (U : Finset E) {x : E → ℝ} (h : Supported U x) :
    restrict U x = x := by
  funext e
  by_cases he : e ∈ U
  · simp [restrict, he]
  · simp [restrict, he, h e he]

/-- The sample-support restriction never worsens a nonnegative weighted
Fréchet objective. The support restriction itself is credited prior work. -/
theorem frechet_restriction {M : Type*} [Fintype M]
    (U : Finset E) (weight : M → ℝ) (data : M → E → ℝ)
    (hw : ∀ m, 0 ≤ weight m) (hdata : ∀ m, Admissible C (data m))
    (hsupport : ∀ m, Supported U (data m)) {x : E → ℝ} (hx : Admissible C x) :
    frechet C weight data (restrict U x) ≤ frechet C weight data x := by
  apply Finset.sum_le_sum
  intro m _
  apply mul_le_mul_of_nonneg_left _ (hw m)
  have h := restriction_contraction U hx (hdata m)
  rw [restrict_eq_of_supported U (hsupport m)] at h
  exact (sq_le_sq₀ (intrinsic_nonneg (restrict_admissible U hx) (hdata m))
    (intrinsic_nonneg hx (hdata m))).2 h

end Projection
end CentroidSOCP
