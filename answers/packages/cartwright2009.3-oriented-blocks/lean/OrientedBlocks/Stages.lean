module

public import OrientedBlocks.SumLength

set_option autoImplicit false

@[expose] public section

noncomputable section
namespace OrientedBlocks
open Finset
open scoped Classical
open Filter Topology

variable {σ : Type} [Fintype σ] {em : Emissions σ} {b : Parameters} {z w : ℝ}

theorem ancestor_nonneg (hb : valid b) (he : validEmissions em) :
    ∀ p, 0 ≤ ancestorWeight b em p := by
  intro p
  have hp := (hb.1 0).1.le
  have hq := (hb.1 1).1.le
  have hn := (sub_pos.mpr (hb.1 0).2.1).le
  have hm := (sub_pos.mpr (hb.1 1).2.1).le
  exact ite_nonneg (ite_nonneg (mul_nonneg hn hm) (mul_nonneg
    (mul_nonneg (mul_nonneg hn hq) (hb.2.1.1.1 _)) (word_positive he _).le))
    (ite_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp hm) (hb.2.1.1.1 _))
      (word_positive he _).le) (ite_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg hp hq) (hb.2.1.1.1 _)) (shared_nonneg he p)) le_rfl))

theorem ancestor_sum (hb : valid b) (he : validEmissions em)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    HasWeight (ancestorWeight b em) z w (ancestralPgf b z w) := by
  have hzw : z*w ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hz.1 hw.1,(mul_le_of_le_one_right hz.1 hw.2).trans hz.2⟩
  have h₀ := hasSum_ite_eq (([],[]) : WordPair σ) ((1-b.p 0)*(1-b.p 1))
  have h₁ := (first_axis (unilateral_sum he hb.2.1 hz)).mul_left (b.p 0*(1-b.p 1))
  have h₂ := (second_axis (unilateral_sum he hb.2.1 hw)).mul_left ((1-b.p 0)*b.p 1)
  have h₃ := (diagonal_sum he hb.2.1 hzw).mul_left (b.p 0*b.p 1)
  refine ⟨ancestor_nonneg hb he,(((h₀.add h₁).add h₂).add h₃).congr_fun ?_⟩
  rintro ⟨x,y⟩
  by_cases hx : x.length = 0
  · have ex := List.length_eq_zero_iff.mp hx
    subst x
    cases y <;> simp [weighted,ancestorWeight,hb.2.1.2]
    ring
  have nx : x ≠ [] := fun h => hx (by simp [h])
  by_cases hy : y.length = 0
  · have ey := List.length_eq_zero_iff.mp hy
    subst y
    simp [weighted,ancestorWeight,nx]
    ring
  have ny : y ≠ [] := fun h => hy (by simp [h])
  by_cases hxy : x.length = y.length <;>
    simp [weighted,ancestorWeight,sharedWord,nx,ny,hxy,mul_pow]
  ring

theorem insert_nonneg (hb : valid b) (he : validEmissions em) (i : Fin 2) (x : List σ) :
    0 ≤ insertWeight b em i x :=
  ite_nonneg (sub_pos.mpr (hb.1 i).2.2.2).le
    (mul_nonneg (mul_nonneg (hb.1 i).2.2.1.le (hb.2.2.1.1 _)) (word_positive he _).le)

theorem insert_sum (hb : valid b) (he : validEmissions em) (i : Fin 2)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun x => insertWeight b em i x * z^x.length) (insertPgf b i z) := by
  have h₀ := hasSum_ite_eq ([] : List σ) (1-b.u i)
  have h₁ := (unilateral_sum he hb.2.2 hz).mul_left (b.u i)
  apply (h₀.add h₁).congr_fun
  rintro (_|⟨x,xs⟩) <;> simp [insertWeight,hb.2.2.2,mul_assoc]

theorem first_sum (hb : valid b) (he : validEmissions em)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasWeight (firstInsertWeight b em) z w (insertPgf b 0 z) := by
  refine ⟨fun p => ite_nonneg (insert_nonneg hb he _ _) le_rfl,
    (first_axis (insert_sum hb he 0 hz)).congr_fun ?_⟩
  rintro ⟨x,_|_⟩ <;> simp [weighted,firstInsertWeight]

theorem second_sum (hb : valid b) (he : validEmissions em)
    (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    HasWeight (secondInsertWeight b em) z w (insertPgf b 1 w) := by
  refine ⟨fun p => ite_nonneg (insert_nonneg hb he _ _) le_rfl,
    (second_axis (insert_sum hb he 1 hw)).congr_fun ?_⟩
  rintro ⟨_|_,y⟩ <;> simp [weighted,secondInsertWeight]
end OrientedBlocks
