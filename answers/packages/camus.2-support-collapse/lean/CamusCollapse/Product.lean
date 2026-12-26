module
public import CamusCollapse.Hoeffding
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CamusCollapse
open Finset Filter
open scoped Classical

private lemma trial_nonneg (ρ : ℝ) (f : Vector) (hf : distribution f)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (y : Option Label) : 0 ≤ trial ρ f y := by
  cases y with
  | none => exact sub_nonneg.mpr hr'
  | some i => exact mul_nonneg hr (hf.1 i)

private lemma factor (k : ℕ) (w : Option Label → ℝ) :
    ∑ x : Fin k → Option Label, ∏ i, w (x i) = (∑ y, w y)^k := by
  have h := Fintype.prod_sum (κ := fun _ : Fin k => Option Label) (fun _ i => w i)
  simpa only [prod_const, card_univ, Fintype.card_fin] using h.symm

theorem jointLaw (k : ℕ) (ρ : ℝ) (f : Vector) (hf : distribution f) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) :
    (∀ x : Fin k → Option Label, 0 ≤ mass ρ f x) ∧
    ∑ x : Fin k → Option Label, mass ρ f x = 1 := by
  refine ⟨fun x => prod_nonneg (fun i _ => trial_nonneg ρ f hf hr hr' (x i)), ?_⟩
  unfold mass
  rw [factor, Fintype.sum_option]
  simp only [trial, ← mul_sum, hf.2, mul_one, sub_add_cancel, one_pow]

private lemma count_score {k : ℕ} (x : Fin k → Option Label) (Z : Vector) :
    ∑ i, counts x i * Z i = ∑ i, (x i).elim 0 Z := by
  simp_rw [counts, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  cases hx : x i <;> simp [ite_mul]

theorem sampleTail (k : ℕ) (ρ : ℝ) (f Z : Vector) (a g : ℝ) (hf : distribution f)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (hb : ∀ i, a ≤ Z i ∧ Z i ≤ a + 2)
    (hg : 0 ≤ g) (hm : g ≤ ∑ i, f i * Z i) :
    (∑ x : Fin k → Option Label,
      if (∑ i, counts x i * Z i) ≤ 0 then mass ρ f x else 0) ≤ tailFactor ρ g ^ k := by
  let w (y : Option Label) := trial ρ f y * Real.exp (-g * y.elim 0 Z)
  have hw (y : Option Label) : 0 ≤ w y :=
    mul_nonneg (trial_nonneg ρ f hf hr hr' y) (Real.exp_pos _).le
  have bound : ∑ y, w y ≤ tailFactor ρ g := by
    rw [Fintype.sum_option]
    simp only [w, trial, Option.elim_none, Option.elim_some, mul_zero, Real.exp_zero,
      mul_one, mul_assoc, ← mul_sum, tailFactor]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (oneTrial f Z a g hf hb hg hm) hr) _
  calc
    _ ≤ ∑ x : Fin k → Option Label, ∏ i, w (x i) := by
      refine sum_le_sum fun x _ => ?_
      split_ifs with h
      · unfold w
        rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← count_score]
        exact le_mul_of_one_le_right ((jointLaw k ρ f hf hr hr').1 x)
          (Real.one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hg) h))
      · exact prod_nonneg fun i _ => hw (x i)
    _ = (∑ y, w y)^k := factor k w
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun y _ => hw y) bound k

end CamusCollapse
