module
public import PairedMetricRooting.Defs
public import PairedMetricRooting.Tolerance
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PairedMetricRooting
open Finset Filter
open scoped Classical

theorem uniform_risk {k : ℕ} (hk : 0 < k) (mass : ℝ) (hm : 0 ≤ mass)
    (success err : Fin k → ℝ) (hs : ∑ i, success i ≤ 1)
    (he : ∀ i, mass * (1-success i) ≤ err i) :
    ∃ i, mass * (1 - 1/(k:ℝ)) ≤ err i := by
  have small : ∃ i, success i ≤ 1/(k:ℝ) := by
    by_contra! h
    have ne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩, mem_univ _⟩
    have lt := sum_lt_sum_of_nonempty ne fun i _ => h i
    have kp : 0 < (k:ℝ) := by positivity
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ kp.ne'] at lt
    exact (not_lt.mpr hs) lt
  obtain ⟨i, hi⟩ := small
  exact ⟨i, (mul_le_mul_of_nonneg_left (sub_le_sub_left hi 1) hm).trans (he i)⟩

theorem path_length {Q : ℕ} (sizes : ℕ → ℕ) (start : sizes 0 ≤ 2^Q)
    (step : ∀ i, i < Q → sizes (i+1) ≤ (sizes i + 1)/2) : sizes Q ≤ 1 := by
  induction Q generalizing sizes with
  | zero => simpa using start
  | succ Q ih =>
    apply ih (fun i => sizes (i+1))
    · exact halving_step Q _ _ start (step 0 (Nat.succ_pos _))
    · exact fun i hi => step (i+1) (Nat.succ_lt_succ hi)

open MeasureTheory

theorem path_risk {Ω : Type*} [MeasurableSpace Ω] {Q : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E failure : Set Ω)
    (bad : Fin Q → Set Ω) (tail : ℝ)
    (risk : ∀ i, μ.real (bad i) ≤ tail)
    (path : ∀ ω ∈ E, (∀ i, ω ∉ bad i) → ω ∉ failure) :
    μ.real failure ≤ μ.real Eᶜ + Q*tail := by
  have sub : failure ⊆ Eᶜ ∪ ⋃ i, bad i := by
    intro ω fail
    by_cases h : ω ∈ E
    · right
      by_contra hbad
      exact path ω h (fun i hi => hbad (Set.mem_iUnion.mpr ⟨i,hi⟩)) fail
    · exact Or.inl h
  apply (measureReal_mono sub).trans
  apply (measureReal_union_le _ _).trans
  refine add_le_add le_rfl ((measureReal_iUnion_fintype_le bad).trans ?_)
  simpa using sum_le_sum (s := univ) fun i _ => risk i

end PairedMetricRooting
