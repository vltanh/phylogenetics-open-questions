module
public import CamusQuartetStop.Defs
import Mathlib.Tactic
@[expose] public noncomputable section
namespace CamusQuartetStop
open Finset Filter
open scoped Classical


theorem msc_excess {State : Type*} [Fintype State] (w length : State → ℝ)
    (display : State → Resolution) (hw : isLaw w)
    (hpos : ∀ s, 0 < w s ∧ 0 < length s)
    (hmissing : ∃ q : Resolution, ∀ s, display s ≠ q) (q : Resolution) :
    excess (mixture w length display) q =
      ∑ s, w s * (if display s = q then 1 - Real.exp (-length s) else 0) ∧
    (0 < excess (mixture w length display) q ↔ ∃ s, display s = q) := by
  let base := ∑ s, w s * (Real.exp (-length s) / 3)
  let extra (i : Resolution) :=
    ∑ s, w s * (if display s = i then 1 - Real.exp (-length s) else 0)
  have line (i : Resolution) : mixture w length display i = base + extra i := by
    simp [mixture,mscMass,base,extra,mul_add,sum_add_distrib]
  have pos (s : State) : 0 < 1 - Real.exp (-length s) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (hpos s).2))
  have nn (i : Resolution) (s : State) :
      0 ≤ w s * (if display s = i then 1 - Real.exp (-length s) else 0) :=
    mul_nonneg (hw.1 s) (by split; exact (pos s).le; exact le_rfl)
  have zero (i : Resolution) (hi : ∀ s, display s ≠ i) : extra i = 0 :=
    sum_eq_zero fun s _ => by simp [hi s]
  have scored : excess (mixture w length display) q = extra q := by
    have leq (i : Resolution) : mixture w length display q - mixture w length display i ≤
        extra q := by
      rw [line,line]
      have hn : 0 ≤ extra i := sum_nonneg fun s _ => nn i s
      linarith
    apply le_antisymm (max_le (leq 0) (max_le (leq 1) (leq 2)))
    obtain ⟨i,hi⟩ := hmissing
    have h : extra q ≤ mixture w length display q - mixture w length display i := by
      rw [line,line,zero i hi]
      exact le_of_eq (by ring)
    refine h.trans ?_
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨scored,?_⟩
  rw [scored]
  constructor
  · intro h
    by_contra! h'
    exact h.ne' (zero q h')
  · rintro ⟨s,hs⟩
    apply sum_pos' (fun t _ => nn q t)
    exact ⟨s,mem_univ _,by simp [hs,mul_pos (hpos s).1 (pos s)]⟩

theorem hidden_gall {Ω : Type*} (joined separate : Ω → ℝ)
    («λ» x y : ℝ) («hλ» : 0 < «λ» ∧ «λ» < 1) (hx : 0 < x) (hy : 0 < y) :
    ∃ stem : ℝ, 0 < stem ∧
      ∀ ω, (1 - «λ») * stemLaw joined separate (Real.exp (-x)) ω +
            «λ» * stemLaw joined separate (Real.exp (-(x+y))) ω =
          stemLaw joined separate (Real.exp (-stem)) ω := by
  let a := survivalMixture «λ» x y
  obtain ⟨hl,hu⟩ := «hλ»
  have low := sub_pos.mpr hu
  have ha : 0 < a := by unfold a survivalMixture; positivity
  have hb : a < 1 := by
    have h₁ := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
    have h₂ := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (add_pos hx hy))
    unfold a survivalMixture
    linarith [mul_lt_mul_of_pos_left h₁ low,mul_lt_mul_of_pos_left h₂ hl]
  refine ⟨-Real.log a, neg_pos.mpr (Real.log_neg ha hb), fun ω => ?_⟩
  rw [neg_neg, Real.exp_log ha]
  unfold stemLaw a survivalMixture
  ring

end CamusQuartetStop
