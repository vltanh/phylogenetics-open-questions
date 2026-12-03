import CladeClosure.Joint

namespace CladeClosure

variable {R I X : Type*} [Fintype R] [Nonempty R]
  [Fintype I] [Nonempty I] [DecidableEq I]

theorem rowMax_tilted (A : R → I → ℝ) (strict : R → Bool)
    (δ : ℝ) (x : I → ℝ) (r : R) :
    rowMax (tiltedA A strict δ) x r = rowMax A x r + if strict r then δ else 0 := by
  exact rowMax_shift A x r (if strict r then δ else 0)

theorem mixed_iff_positive_margin (A B : R → I → ℝ) (strict : R → Bool) (x : I → ℝ) :
    MixedMatrix A B strict x ↔
      ∃ δ : ℝ, 0 < δ ∧ MatrixMargin (tiltedA A strict δ) B 0 x := by
  classical
  constructor
  · intro hx
    let δ := -finiteMax (fun r => if strict r then -(rowMax B x r - rowMax A x r) else (-1 : ℝ))
    have hδ : 0 < δ := by
      have hm : finiteMax (fun r => if strict r then -(rowMax B x r - rowMax A x r) else (-1 : ℝ)) < 0 := by
        apply (finiteMax_lt_iff _ _).mpr
        intro r
        cases hs : strict r with
        | false => simp only [hs, Bool.false_eq_true, ↓reduceIte]; norm_num
        | true =>
          have hr := hx r
          simp only [hs, ↓reduceIte] at hr ⊢
          linarith
      dsimp [δ]
      linarith
    refine ⟨δ, hδ, fun r => ?_⟩
    rw [rowMax_tilted]
    cases hs : strict r with
    | false =>
      have hr := hx r
      simpa only [hs, Bool.false_eq_true, ↓reduceIte, add_zero] using hr
    | true =>
      have hm := le_finiteMax
        (fun r => if strict r then -(rowMax B x r - rowMax A x r) else (-1 : ℝ)) r
      simp only [hs, ↓reduceIte, add_zero]
      simp only [hs, ↓reduceIte] at hm
      dsimp [δ]
      linarith
  · rintro ⟨δ, hδ, hx⟩ r
    have hr := hx r
    rw [rowMax_tilted] at hr
    cases hs : strict r with
    | false => simpa only [hs, Bool.false_eq_true, ↓reduceIte, add_zero] using hr
    | true =>
      simp only [hs, ↓reduceIte, add_zero] at hr ⊢
      linarith

theorem mixed_cycle_characterization (A B : R → I → ℝ) (strict : R → Bool) :
    (∃ x, MixedMatrix A B strict x) ↔
      ∃ δ : ℝ, 0 < δ ∧ ∃ σ : R → I,
        NoPositiveSimpleCycles (policyEdge σ) (policyWeight (tiltedA A strict δ) B σ 0) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨δ, hδ, hm⟩ := (mixed_iff_positive_margin A B strict x).mp hx
    exact ⟨δ, hδ, (matrix_cycle_characterization _ _ 0).mp ⟨x, hm⟩⟩
  · rintro ⟨δ, hδ, hσ⟩
    obtain ⟨x, hx⟩ := (matrix_cycle_characterization _ _ 0).mpr hσ
    exact ⟨x, (mixed_iff_positive_margin A B strict x).mpr ⟨δ, hδ, hx⟩⟩

theorem coordinate_conditions_bridge (U : I → Dissimilarity X)
    (left right : R → X × X) (strict : R → Bool) (weights : I → ℝ) :
    CoordinateConditions left right strict (tropical U weights) ↔
      MixedMatrix (fun r j => U j (left r).1 (left r).2)
        (fun r j => U j (right r).1 (right r).2) strict weights := by
  rfl

end CladeClosure
