module
public import SidedSplits.Core
import Mathlib.Tactic

@[expose] public noncomputable section

namespace SidedSplits

open Finset
open scoped Classical

variable {X : Type} [DecidableEq X] [Fintype X]

/-- The oriented cut sum and the pendant corrections at distinct taxa. -/
theorem reconstruction_cut (w : Finset X → ℝ) (t : ℝ) (x y : X) (hxy : x ≠ y) :
    reconstructionUsing w t x y =
      (∑ A ∈ (Finset.univ : Finset X).powerset, w A / 2 * cut A x y) +
        t * (height w - totalAt w x) / 2 + t * (height w - totalAt w y) / 2 := by
  have hcut : (∑ A ∈ (Finset.univ : Finset X).powerset, w A / 2 * cut A x y) =
      (totalAt w x + totalAt w y) / 2 - sharedAt w x y := by
    unfold totalAt sharedAt
    rw [← sum_add_distrib, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun A _ => ?_
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [cut, hx, hy]
  rw [reconstructionUsing, ite_eq_right hxy, hcut]
  ring

namespace Pendant

def extra (f : X → ℝ) (A : Finset X) : ℝ :=
  ∑ z : X, if A = {z} then f z else 0

lemma support (w : Finset X → ℝ) (f : X → ℝ) (A : Finset X)
    (h : 0 < w A / 2 + extra f A) :
    0 < w A ∨ ∃ z : X, A = {z} ∧ 0 < f z := by
  by_cases hw : 0 < w A
  · exact Or.inl hw
  right
  by_contra! hn
  have he : extra f A ≤ 0 := by
    refine sum_nonpos fun z _ => ?_
    split
    · exact hn z ‹A = {z}›
    · exact le_rfl
  linarith

lemma sum_extra (f : X → ℝ) (x y : X) (hxy : x ≠ y) :
    (∑ A ∈ (Finset.univ : Finset X).powerset, extra f A * cut A x y) = f x + f y := by
  have h (z : X) : f z * cut {z} x y =
      (if x = z then f z else 0) + (if y = z then f z else 0) := by
    by_cases hx : x = z
    · subst z
      simp [cut, hxy.symm]
    by_cases hy : y = z <;> simp [cut, hx, hy]
  simp only [extra, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_powerset, subset_univ, ↓reduceIte, h, sum_add_distrib]
  simp

lemma singleton_left (z : X) (A : Finset X) : ¬ Crosses univ {z} A := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩, _⟩
  simp only [mem_inter, mem_sdiff, mem_singleton] at hx hy
  exact hy.2 (hy.1.symm ▸ hx.1 ▸ hx.2)

lemma singleton_right (A : Finset X) (z : X) : ¬ Crosses univ A {z} := by
  rintro ⟨hi, hl, hr, ho⟩
  apply singleton_left z A
  exact ⟨by rwa [inter_comm], hr, hl, by rwa [union_comm]⟩

end Pendant

/-- Nonnegative compatible side weights give a compatible cut representation
after adding the pendant corrections. -/
theorem compatible_reconstructionUsing (w : Finset X → ℝ)
    (hw : ∀ A, 0 ≤ w A ∧ (0 < w A → ProperSide Finset.univ A))
    (hcross : ∀ A C, 0 < w A → 0 < w C → ¬ Crosses Finset.univ A C)
    (t : ℝ) (ht0 : 0 ≤ t) (_ht1 : t ≤ 1) :
    CompatibleSplitPseudometric (reconstructionUsing w t) := by
  let f := fun z : X =>
    if ProperSide univ {z} then t * (height w - totalAt w z) / 2 else 0
  have hf (z : X) : 0 ≤ f z := by
    have hz : totalAt w z ≤ height w :=
      le_csSup (Set.finite_range (totalAt w)).bddAbove (Set.mem_range_self z)
    unfold f
    exact ite_nonneg (div_nonneg (mul_nonneg ht0 (sub_nonneg.mpr hz)) (by norm_num)) le_rfl
  refine ⟨fun A => w A / 2 + Pendant.extra f A, ?_, ?_, ?_⟩
  · intro A
    constructor
    · refine add_nonneg (div_nonneg (hw A).1 (by norm_num)) (sum_nonneg ?_)
      exact fun z _ => ite_nonneg (hf z) le_rfl
    intro h
    rcases Pendant.support w f A h with hA | ⟨z, rfl, hz⟩
    · exact (hw A).2 hA
    by_contra hn
    simp [f, hn] at hz
  · intro A C ha hc
    rcases Pendant.support w f A ha with hA | ⟨z, rfl, _⟩
    · rcases Pendant.support w f C hc with hC | ⟨z, rfl, _⟩
      · exact hcross A C hA hC
      · exact Pendant.singleton_right A z
    · exact Pendant.singleton_left z C
  · intro x y
    by_cases hxy : x = y
    · subst y
      simp [reconstructionUsing, cut]
    have proper (a b : X) (hab : a ≠ b) : ProperSide univ {a} :=
      ⟨subset_univ _, singleton_nonempty _, b, by simp [hab.symm]⟩
    simp only [add_mul, sum_add_distrib, Pendant.sum_extra f x y hxy,
      reconstruction_cut w t x y hxy, f, proper x y hxy, proper y x (Ne.symm hxy), ↓reduceIte,
      add_assoc]

end SidedSplits
