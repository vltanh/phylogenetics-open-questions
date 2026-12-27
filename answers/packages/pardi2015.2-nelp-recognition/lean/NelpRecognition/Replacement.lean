module

public import NelpRecognition.Samples

set_option autoImplicit false

@[expose] public noncomputable section
namespace NelpRecognition

open Function Finset
open scoped Classical

variable {n : ℕ}

private lemma piece_sum (s : Finset (Fin n)) (x : Fin n → ℝ) :
    value (piece s) x = ∑ i ∈ s, x i := by
  simp [value,piece,apply_ite Rat.cast,ite_mul]

private lemma match_zero {x y : ℝ} (h : signMatch x y) : x = 0 ↔ y = 0 :=
  ⟨fun e => le_antisymm (h.2.mp e.le) (h.1.mp e.ge),
    fun e => le_antisymm (h.2.mpr e.le) (h.1.mpr e.ge)⟩

theorem rational_replacement (M : ℚ) (obs : Finset ℚ) (x : Fin n → ℝ)
    (h : inRange M x) (pos : ∀ i, 0 < x i) :
    ∃ y : Fin n → ℚ, (∀ i, 0 < y i) ∧
      (∀ s : Finset (Fin n), ∑ i ∈ s, y i ∈ dictionary n obs M) ∧
      (∀ s t : Finset (Fin n), (∑ i ∈ s, x i) = ∑ i ∈ t, x i ↔
        (∑ i ∈ s, y i) = ∑ i ∈ t, y i) ∧
      ∀ s : Finset (Fin n), ∀ d ∈ obs,
        (∑ i ∈ s, x i) = (d : ℝ) ↔ (∑ i ∈ s, y i) = d := by
  obtain ⟨y,hy,ok⟩ := rational_sample M (equations n obs) x h
  have pool (s : Finset (Fin n)) : piece s ∈ queries n obs :=
    mem_union_left _ (mem_image_of_mem _ (mem_univ s))
  have cmp (s) (u : Form n) (hu : u ∈ queries n obs) :
      signMatch ((∑ i ∈ s, x i) - value u x)
        (((∑ i ∈ s, y i : ℚ) : ℝ) - value u (liftRat y)) := by
    have a := ok (piece s - u) (mem_image.mpr ⟨(piece s,u),mem_product.mpr ⟨pool s,hu⟩,rfl⟩)
    simpa only [value_sub,piece_sum,Rat.cast_sum,liftRat] using a
  refine ⟨y,?_,?_,?_,?_⟩
  · intro i
    have pos' := mt (cmp {i} _ (pool ∅)).2.mpr (by simpa [piece_sum] using not_le.mpr (pos i))
    simpa [piece_sum] using pos'
  · intro s
    exact mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨s,mem_univ _,rfl⟩⟩
  · intro s t
    have e := match_zero (cmp s _ (pool t))
    rw [sub_eq_zero,sub_eq_zero,piece_sum,piece_sum] at e
    simpa [liftRat,← Rat.cast_sum] using e
  · intro s d hd
    have e := match_zero (cmp s (d,0) (mem_union_right _ (mem_image_of_mem _ hd)))
    simpa [sub_eq_zero,value,← Rat.cast_sum] using e

end NelpRecognition
