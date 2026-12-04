import CertifiedSampling.Defs

namespace CertifiedSampling

theorem le_max3 (x : Point) (c : Fin 3) : x c ≤ max3 x := by
  fin_cases c
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem min3_le (x : Point) (c : Fin 3) : min3 x ≤ x c := by
  fin_cases c
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem max3_le (x : Point) (r : ℝ) (h : ∀ c, x c ≤ r) : max3 x ≤ r :=
  max_le (h 0) (max_le (h 1) (h 2))

theorem le_min3 (x : Point) (r : ℝ) (h : ∀ c, r ≤ x c) : r ≤ min3 x :=
  le_min (h 0) (le_min (h 1) (h 2))

theorem min3_attained (x : Point) : ∃ c, min3 x = x c := by
  rcases le_total (x 0) (min (x 1) (x 2)) with h | h
  · exact ⟨0, min_eq_left h⟩
  · rw [min3, min_eq_right h]
    rcases le_total (x 1) (x 2) with h | h
    · exact ⟨1, min_eq_left h⟩
    · exact ⟨2, min_eq_right h⟩

theorem dist_nonneg (x y : Point) : 0 ≤ dist x y := by
  have h₁ := min3_le (fun c => x c-y c) 0
  have h₂ := le_max3 (fun c => x c-y c) 0
  dsimp [dist]
  linarith

theorem dist_self (x : Point) : dist x x = 0 := by simp [dist, max3, min3]

variable {A : Type*} {S : Finset A} (hS : S.Nonempty) (V : A → Point)

theorem combine_le (coeff : A → ℝ) (c : Fin 3) (r : ℝ)
    (h : ∀ s ∈ S, coeff s+V s c ≤ r) : combine S hS V coeff c ≤ r :=
  Finset.sup'_le hS _ h

theorem le_combine (coeff : A → ℝ) (c : Fin 3) {s : A} (hs : s ∈ S) :
    coeff s+V s c ≤ combine S hS V coeff c := Finset.le_sup' (fun j => coeff j + V j c) hs

theorem combine_attained (coeff : A → ℝ) (c : Fin 3) :
    ∃ s ∈ S, combine S hS V coeff c = coeff s+V s c :=
  Finset.exists_mem_eq_sup' hS _

theorem projection_le (x : Point) (c : Fin 3) : projection S hS V x c ≤ x c := by
  apply combine_le
  intro s hs
  have := min3_le (fun j => x j-V s j) c
  dsimp [coefficients]
  linarith

theorem projection_contact (x : Point) : ∃ c, projection S hS V x c = x c := by
  rcases hS with ⟨s, hs⟩
  rcases min3_attained (fun c => x c-V s c) with ⟨c, hc⟩
  refine ⟨c, le_antisymm (projection_le ⟨s, hs⟩ V x c) ?_⟩
  have h := le_combine ⟨s, hs⟩ V (coefficients V x) c hs
  change coefficients V x s+V s c ≤ projection S ⟨s, hs⟩ V x c at h
  dsimp [coefficients] at h
  linarith

theorem projection_min_difference (x : Point) :
    min3 (fun c => x c-projection S hS V x c) = 0 := by
  apply le_antisymm
  · rcases projection_contact hS V x with ⟨c, hc⟩
    have := min3_le (fun j => x j-projection S hS V x j) c
    linarith
  · apply le_min3
    intro c
    have := projection_le hS V x c
    linarith

/-- The standard residuated projection is proved here, not postulated. -/
theorem projection_nearest (x : Point) (coeff : A → ℝ) :
    dist x (projection S hS V x) ≤ dist x (combine S hS V coeff) := by
  let y := combine S hS V coeff
  let β := min3 (fun c => x c-y c)
  have hcoef : ∀ s ∈ S, β+coeff s ≤ coefficients V x s := by
    intro s hs
    apply le_min3
    intro c
    have hb := min3_le (fun j => x j-y j) c
    have hs' := le_combine hS V coeff c hs
    change coeff s+V s c ≤ y c at hs'
    change β ≤ x c-y c at hb
    linarith
  have hdom : ∀ c, y c+β ≤ projection S hS V x c := by
    intro c
    rcases combine_attained hS V coeff c with ⟨s, hs, heq⟩
    have ha := hcoef s hs
    have hp := le_combine hS V (coefficients V x) c hs
    change coefficients V x s+V s c ≤ projection S hS V x c at hp
    change y c = coeff s+V s c at heq
    linarith
  unfold dist
  rw [projection_min_difference]
  simp only [sub_zero]
  apply max3_le
  intro c
  have hmax := le_max3 (fun j => x j-y j) c
  have hd := hdom c
  change x c-projection S hS V x c ≤ max3 (fun j => x j-y j)-β
  linarith

theorem projection_exact (x : Point) :
    InHull S hS V (projection S hS V x) ∧
      ∀ y, InHull S hS V y → dist x (projection S hS V x) ≤ dist x y := by
  refine ⟨⟨coefficients V x, rfl⟩, ?_⟩
  rintro y ⟨coeff, rfl⟩
  exact projection_nearest hS V x coeff

end CertifiedSampling
