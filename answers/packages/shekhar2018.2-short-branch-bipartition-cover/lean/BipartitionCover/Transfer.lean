module
public import BipartitionCover.Defs
@[expose] public section
namespace BipartitionCover
open scoped BigOperators

/-- Event comparison in an actual finite coupling, not an assumed total-variation conclusion. -/
theorem coupled_event_bound {Ω : Type*} [Fintype Ω] (μ : FiniteLaw Ω)
    (E F D : Ω → Prop) (hagree : ∀ x, ¬D x → (E x ↔ F x)) :
    |eventMass μ E-eventMass μ F| ≤ eventMass μ D := by
  classical
  have hpoint : ∀ x, (if E x then (1:ℝ) else 0) ≤
      (if F x then (1:ℝ) else 0)+(if D x then (1:ℝ) else 0) := by
    intro x
    by_cases hd : D x <;> by_cases he : E x <;> by_cases hf : F x <;>
      simp_all
  have hpoint' : ∀ x, (if F x then (1:ℝ) else 0) ≤
      (if E x then (1:ℝ) else 0)+(if D x then (1:ℝ) else 0) := by
    intro x
    by_cases hd : D x <;> by_cases he : E x <;> by_cases hf : F x <;>
      simp_all
  have hEF := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (μ.nonneg x))
  have hFE := Finset.sum_le_sum (s := Finset.univ)
    (fun x _ => mul_le_mul_of_nonneg_left (hpoint' x) (μ.nonneg x))
  simp only [mul_add, Finset.sum_add_distrib] at hEF hFE
  unfold eventMass
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Union bound for arbitrary dependent edge/locus bad events. -/
theorem finite_event_union_bound {Ω J : Type*} [Fintype Ω] [Fintype J]
    (μ : FiniteLaw Ω) (bad : J → Ω → Prop) :
    eventMass μ (fun x => ∃ j, bad j x) ≤ ∑ j, eventMass μ (bad j) := by
  classical
  unfold eventMass
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x hx
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (μ.nonneg x)
  by_cases hb : ∃ j, bad j x
  · obtain ⟨j, hj⟩ := hb
    have hsum := Finset.single_le_sum
      (s := Finset.univ) (f := fun i : J => if bad i x then (1:ℝ) else 0)
      (fun i _ => by split <;> norm_num) (Finset.mem_univ j)
    simpa [hj, show ∃ i, bad i x from ⟨j,hj⟩] using hsum
  · simp [hb]

/-- Per-edge exponential-waiting bounds imply the finite coupling error.
`J` indexes locus/edge pairs; its events can have arbitrary dependence. -/
theorem coupled_union_bound {Ω J : Type*} [Fintype Ω] [Fintype J]
    (μ : FiniteLaw Ω) (E F : Ω → Prop) (bad : J → Ω → Prop)
    (β : ℝ) (hbad : ∀ j, eventMass μ (bad j) ≤ β)
    (hagree : ∀ x, (∀ j, ¬bad j x) → (E x ↔ F x)) :
    |eventMass μ E-eventMass μ F| ≤ (Fintype.card J:ℝ)*β := by
  have h := coupled_event_bound μ E F (fun x => ∃ j, bad j x) (by
    intro x hx
    apply hagree x
    intro j hj
    exact hx ⟨j,hj⟩)
  apply le_trans h
  apply le_trans (finite_event_union_bound μ bad)
  calc
    (∑ j, eventMass μ (bad j)) ≤ ∑ _j : J, β := Finset.sum_le_sum (fun j _ => hbad j)
    _ = _ := by simp

/-- The concrete positive branch length used to transfer the obstruction. -/
theorem positive_branch_transfer (k : ℕ) {H F₀ Fε : ℝ}
    (hH : 0 < H) (hstar : 2/3 ≤ F₀)
    (hgap : |Fε-F₀| ≤ (k:ℝ)*H*(1/(6*H*((k:ℝ)+1)))) :
    1/2 < Fε := by
  have hg := (abs_le.mp hgap).1
  have hratio : (k:ℝ)*H*(1/(6*H*((k:ℝ)+1))) < 1/6 := by
    have hHn : H ≠ 0 := ne_of_gt hH
    have hk : (k:ℝ)+1 ≠ 0 := by positivity
    field_simp [hHn, hk]
    <;> nlinarith [hH, show (0:ℝ) ≤ k by positivity]
  linarith

/-- Combining the taxon and confidence obstructions retains both logarithms. -/
theorem combine_obstructions {k scale a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ scale)
    (h₁ : scale*a/256 ≤ k) (h₂ : scale*b/16 ≤ k) :
    scale*(a+b)/512 ≤ k := by
  have hsb : 0 ≤ scale*b := mul_nonneg hs hb
  nlinarith

end BipartitionCover
