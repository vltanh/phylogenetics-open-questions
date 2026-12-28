module

public import QuartetReplication.Envelope
public import QuartetReplication.Power

@[expose] public section

open Finset Real
open scoped Classical

namespace QuartetReplication

variable {I K Ω : Type*} [finiteI : Fintype I] [finiteK : Fintype K] [finiteΩ : Fintype Ω]

omit finiteI finiteK finiteΩ in
theorem regret_cell (Y : I → Ω → Fin 3) (h : List Ω) (i : I)
    (a : Fin 3 → ℝ) (ha : ∀ x, 0 ≤ a x) (has : ∑ x, a x = 1)
    (he : ∀ x, tally Y i x h = h.length * a x) :
    (∑ x, tally Y i x h * log (a x)) ≤ rowPrediction Y i h + regretBound h.length := by
  let k := fun x => hits Y i x h
  have sp (x) (z : a x = 0) : k x = 0 := by
    have e := he x
    rw [count_identity, z, mul_zero] at e
    exact_mod_cast e
  have hb := log_type_bound k a ha has sp
  have hs : ∑ x, k x = h.length := hits_sum Y h i
  rw [hs] at hb
  rw [← exp_le_exp, exp_add, regretBound, exp_log (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < h.length.factorial by positivity)
  simp only [count_identity]
  refine hb.trans (le_of_eq ?_)
  have hf := row_factorial Y h i
  rw [Nat.factorial_succ, Nat.factorial_succ] at hf
  push_cast at hf
  dsimp [k]
  linarith only [hf]

omit finiteK finiteΩ in
theorem prediction_grouped (w : I → ℝ) (Y : I → Ω → Fin 3) (h : List Ω) :
    predictionScore w Y (addOne Y) h = ∑ i, w i * rowPrediction Y i h := by
  induction h with
  | nil => simp [predictionScore, rowPrediction]
  | cons ω h ih => simp only [predictionScore, rowPrediction, ih, mul_add, sum_add_distrib]

omit finiteK finiteΩ in
theorem predictor_regret (w : I → ℝ) (Y : I → Ω → Fin 3)
    (a : I → Fin 3 → ℝ) (h : List Ω)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (ha : ∀ i x, 0 ≤ a i x) (has : ∀ i, ∑ x, a i x = 1)
    (he : ∀ i x, tally Y i x h = h.length * a i x) :
    fitScore w Y a h ≤ predictionScore w Y (addOne Y) h + regretBound h.length := by
  rw [fit_grouped, prediction_grouped]
  apply le_trans (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (regret_cell Y h i (a i) (ha i) (has i) (he i)) (hw i))
  simp only [mul_add, sum_add_distrib, ← sum_mul, hws, one_mul, le_refl]

omit finiteK in
theorem rank_control (law : List Ω → Ω → ℝ) (w : I → ℝ) (Y : I → Ω → Fin 3)
    (r : I → Fin 3 → ℝ) (b : ℝ) (family : ℕ → (I → Fin 3 → ℝ) → Prop)
    (cap d n : ℕ) (hd : d ≤ cap) (hmem : family d r)
    (hp : ∀ h ω, 0 ≤ law h ω) (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (hr : ∀ i x, 0 < r i x) (hY : ∀ h i x, reportMass (law h) Y i x = r i x) :
    crossingMass law (excessFlag family cap d w Y (addOne Y) b) n [] ≤ exp (-b) := by
  exact anytime_selection law w Y (addOne Y) r b family cap d n hd hmem hp hw hws hr hY
    (fun h i => (addOne_distribution Y h i).1) (fun h i => (addOne_distribution Y h i).2)

omit finiteK finiteΩ in
theorem rank_power (w : I → ℝ) (Y : I → Ω → Fin 3) (a : I → Fin 3 → ℝ) (h : List Ω)
    (b : ℝ) (family : ℕ → (I → Fin 3 → ℝ) → Prop) (cap d : ℕ) (hd : d ≤ cap)
    (hw : ∀ i, 0 ≤ w i) (hws : ∑ i, w i = 1)
    (ha : ∀ i x, 0 ≤ a i x) (has : ∀ i, ∑ x, a i x = 1)
    (he : ∀ i x, tally Y i x h = h.length * a i x)
    (sep : ∀ j < d, ∀ r, family j r → (∀ i x, 0 < r i x) ∧ (∀ i, ∑ x, r i x = 1) ∧
      b + regretBound h.length ≤ h.length * ∑ i, w i * ∑ x, (a i x - r i x)^2 / 4) :
    d ≤ selectRank cap (accepted family w Y (addOne Y) b h) := by
  exact reject_ranks w Y a h (addOne Y) b (regretBound h.length) family cap d hd hw ha
    has he (predictor_regret w Y a h hw hws ha has he) sep

end QuartetReplication
