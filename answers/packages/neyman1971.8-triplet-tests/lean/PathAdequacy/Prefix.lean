module
public import PathAdequacy.Rows
import Mathlib.Tactic
@[expose] public noncomputable section
namespace PathAdequacy
open Finset
open scoped Classical

variable {n m : ℕ}

theorem optimum (step : Finset (Fin n) → Fin n → ℝ → ℝ) (start : ℝ)
    (mon : ∀ S i, Monotone (step S i))
    (V : Finset (Fin n) → ℝ) (init : V ∅ = start)
    (upper : ∀ S i, i ∉ S → step S i (V S) ≤ V (insert i S))
    (attain : ∀ S : Finset (Fin n), S.Nonempty →
      ∃ i ∈ S, V S = step (S.erase i) i (V (S.erase i))) (T : Finset (Fin n)) :
    Walk step start T (V T) ∧ ∀ z, Walk step start T z → z ≤ V T := by
  constructor
  · induction T using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with e|h
      · rw [e,init]
        exact .nil
      obtain ⟨i,hi,t⟩ := attain S h
      have w := Walk.extend (notMem_erase i S) (ih _ (erase_ssubset hi))
      rw [insert_erase hi] at w
      rwa [t]
  intro z h
  induction h with
  | nil => exact init.ge
  | extend he _ ih => exact (mon _ _ ih).trans (upper _ _ he)

theorem cut_identity (j : Fin n) (x : Sample n m) :
    2 * tally (span j) x + (tally (into j) x + tally (fromAt j) x) =
      before j x + after j x ∧
    occupies j x = tally (into j) x + tally (fromAt j) x + 2*tally (loopAt j) x := by
  unfold before after occupies
  omega

theorem extreme (S : Finset ℕ) (b : ℕ → ℝ) (s : ℝ) (hs : 1 ≤ s)
    (pos : ∀ i ∈ S, 0 < b i) (u : ℕ) (hu : ∀ i ∈ S, i ≤ u) :
    (∑ i ∈ S, b i * s^i) ≤ (∑ i ∈ S, b i) * s^u := by
  rw [sum_mul]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (hu i hi)) (pos i hi).le

end PathAdequacy
