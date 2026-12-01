import Steppingstone.Defs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace Steppingstone

lemma boolExpectation_const (n : ℕ) (q c : ℝ) :
    boolExpectation n q (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [boolExpectation, ih]; ring

lemma boolExpectation_add (n : ℕ) (q : ℝ) (f g : List Bool → ℝ) :
    boolExpectation n q (fun xs => f xs + g xs) =
      boolExpectation n q f + boolExpectation n q g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [boolExpectation, ih]; ring

lemma boolExpectation_mul (n : ℕ) (q c : ℝ) (f : List Bool → ℝ) :
    boolExpectation n q (fun xs => c * f xs) = c * boolExpectation n q f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [boolExpectation, ih]; ring

lemma boolExpectation_neg (n : ℕ) (q : ℝ) (f : List Bool → ℝ) :
    boolExpectation n q (fun xs => -f xs) = -boolExpectation n q f := by
  simpa only [neg_one_mul] using boolExpectation_mul n q (-1) f

lemma boolExpectation_congr (n : ℕ) (q : ℝ) (f g : List Bool → ℝ)
    (h : ∀ xs, xs.length = n → f xs = g xs) :
    boolExpectation n q f = boolExpectation n q g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
      simp only [boolExpectation]
      rw [ih _ _ (fun xs hx => h (false :: xs) (by simp [hx])),
        ih _ _ (fun xs hx => h (true :: xs) (by simp [hx]))]

lemma boolExpectation_nonneg (n : ℕ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (f : List Bool → ℝ) (hf : ∀ xs, xs.length = n → 0 ≤ f xs) :
    0 ≤ boolExpectation n q f := by
  induction n generalizing f with
  | zero => exact hf [] rfl
  | succ n ih =>
      simp only [boolExpectation]
      exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr hq₁)
          (ih _ (fun xs hx => hf (false :: xs) (by simp [hx]))))
        (mul_nonneg hq₀ (ih _ (fun xs hx => hf (true :: xs) (by simp [hx]))))

lemma boolExpectation_mono (n : ℕ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (f g : List Bool → ℝ) (h : ∀ xs, xs.length = n → f xs ≤ g xs) :
    boolExpectation n q f ≤ boolExpectation n q g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
      exact add_le_add
        (mul_le_mul_of_nonneg_left
          (ih _ _ (fun xs hx => h (false :: xs) (by simp [hx])))
          (sub_nonneg.mpr hq₁))
        (mul_le_mul_of_nonneg_left
          (ih _ _ (fun xs hx => h (true :: xs) (by simp [hx]))) hq₀)

lemma convex_pair_pos {q a b : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (ha : 0 < a) (hb : 0 < b) : 0 < (1 - q) * a + q * b := by
  by_cases hq : q = 0
  · simpa [hq] using ha
  · have hp : 0 < q := lt_of_le_of_ne hq₀ (Ne.symm hq)
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hq₁) ha.le)
      (mul_pos hp hb)

lemma boolExpectation_pos (n : ℕ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (f : List Bool → ℝ) (hf : ∀ xs, xs.length = n → 0 < f xs) :
    0 < boolExpectation n q f := by
  induction n generalizing f with
  | zero => exact hf [] rfl
  | succ n ih =>
      exact convex_pair_pos hq₀ hq₁
        (ih _ (fun xs hx => hf (false :: xs) (by simp [hx])))
        (ih _ (fun xs hx => hf (true :: xs) (by simp [hx])))

lemma boolExpectation_log_le (n : ℕ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (f : List Bool → ℝ) (hf : ∀ xs, xs.length = n → 0 < f xs) :
    boolExpectation n q (fun xs => Real.log (f xs)) ≤
      Real.log (boolExpectation n q f) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
      have hfalse : ∀ xs, xs.length = n → 0 < f (false :: xs) :=
        fun xs hx => hf (false :: xs) (by simp [hx])
      have htrue : ∀ xs, xs.length = n → 0 < f (true :: xs) :=
        fun xs hx => hf (true :: xs) (by simp [hx])
      have hc := strictConcaveOn_log_Ioi.concaveOn.2
        (boolExpectation_pos n hq₀ hq₁ _ hfalse)
        (boolExpectation_pos n hq₀ hq₁ _ htrue)
        (sub_nonneg.mpr hq₁) hq₀ (by ring : 1 - q + q = 1)
      simp only [smul_eq_mul] at hc
      exact (add_le_add
        (mul_le_mul_of_nonneg_left (ih _ hfalse) (sub_nonneg.mpr hq₁))
        (mul_le_mul_of_nonneg_left (ih _ htrue) hq₀)).trans hc

/-- Extract the probability of the all-low event from an actual iid sample. -/
lemma boolExpectation_all_false (n : ℕ) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (f : List Bool → ℝ) (hf : ∀ xs, xs.length = n → 0 ≤ f xs) :
    (1 - q) ^ n * f (List.replicate n false) ≤ boolExpectation n q f := by
  induction n generalizing f with
  | zero => simp [boolExpectation]
  | succ n ih =>
      have hfalse := ih (fun xs => f (false :: xs))
        (fun xs hx => hf (false :: xs) (by simp [hx]))
      have htrue := boolExpectation_nonneg n hq₀ hq₁ (fun xs => f (true :: xs))
        (fun xs hx => hf (true :: xs) (by simp [hx]))
      have hm := mul_le_mul_of_nonneg_left hfalse (sub_nonneg.mpr hq₁)
      have hp := mul_nonneg hq₀ htrue
      simp only [boolExpectation, List.replicate_succ, pow_succ]
      nlinarith

lemma sum_bitWeight_nonneg {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (xs : List Bool) : 0 ≤ (xs.map (bitWeight lo hi)).sum := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
      have hb : 0 ≤ bitWeight lo hi b := by cases b <;> simpa [bitWeight]
      simpa using add_nonneg hb ih

lemma sampleRatio_pos {lo hi : ℝ} (hlo : 0 < lo) (hhi : 0 < hi)
    (xs : List Bool) (hx : 0 < xs.length) : 0 < sampleRatio lo hi xs := by
  have hs : 0 < (xs.map (bitWeight lo hi)).sum := by
    cases xs with
    | nil => simp at hx
    | cons b xs =>
        have hb : 0 < bitWeight lo hi b := by cases b <;> simpa [bitWeight]
        simpa using add_pos_of_pos_of_nonneg hb (sum_bitWeight_nonneg hlo.le hhi.le xs)
  exact div_pos hs (by exact_mod_cast hx)

lemma sampleRatio_le_one {lo hi : ℝ} (hlo : lo ≤ 1) (hhi : hi ≤ 1)
    (xs : List Bool) (hx : 0 < xs.length) : sampleRatio lo hi xs ≤ 1 := by
  have hs : (xs.map (bitWeight lo hi)).sum ≤ (xs.length : ℝ) := by
    clear hx
    induction xs with
    | nil => simp
    | cons b xs ih =>
        have hb : bitWeight lo hi b ≤ 1 := by cases b <;> simpa [bitWeight]
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        linarith
  exact (div_le_one (by exact_mod_cast hx)).mpr hs

lemma sampleRatio_all_false (m : ℕ) (lo hi : ℝ) :
    sampleRatio lo hi (List.replicate (m + 1) false) = lo := by
  have hn : (m : ℝ) + 1 ≠ 0 := by positivity
  simp [sampleRatio, bitWeight, List.sum_replicate, nsmul_eq_mul, hn]

lemma boolExpectation_sum (n : ℕ) (q lo hi : ℝ) :
    boolExpectation n q (fun xs => (xs.map (bitWeight lo hi)).sum) =
      n * ratioMean q lo hi := by
  induction n with
  | zero => simp [boolExpectation]
  | succ n ih =>
      simp only [boolExpectation, List.map_cons, List.sum_cons]
      simp [bitWeight, boolExpectation_add, boolExpectation_const, ih,
        ratioMean, Nat.cast_add, Nat.cast_one] <;> ring

lemma boolExpectation_ratio (m : ℕ) (q lo hi : ℝ) :
    boolExpectation (m + 1) q (sampleRatio lo hi) = ratioMean q lo hi := by
  have hn : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  calc
    boolExpectation (m + 1) q (sampleRatio lo hi) =
        boolExpectation (m + 1) q
          (fun xs => (((m + 1 : ℕ) : ℝ))⁻¹ * (xs.map (bitWeight lo hi)).sum) := by
            apply boolExpectation_congr
            intro xs hx
            simp [sampleRatio, hx, div_eq_mul_inv, mul_comm]
    _ = _ := by rw [boolExpectation_mul, boolExpectation_sum]; field_simp

theorem finiteGap_nonneg (m : ℕ) {q lo hi : ℝ}
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hlo : 0 < lo) (hhi : 0 < hi) :
    0 ≤ finiteGap m q lo hi := by
  have h := boolExpectation_log_le (m + 1) hq₀ hq₁ (sampleRatio lo hi)
    (fun xs hx => sampleRatio_pos hlo hhi xs (by omega))
  rw [boolExpectation_ratio] at h
  exact sub_nonneg.mpr h

/-- Quantitative failure already at the prior rung, for two positive likelihoods. -/
theorem prior_stage_lower_bound (m : ℕ) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 ≤ R) :
    (1 / 2 : ℝ) ^ (m + 1) * δ * R - Real.log 2 ≤
      finiteGap m (1 / 2) (Real.exp (-δ * R)) 1 := by
  let lo := Real.exp (-δ * R)
  have hlo : 0 < lo := Real.exp_pos _
  have hlo₁ : lo ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hnonneg : ∀ xs, xs.length = m + 1 →
      0 ≤ -Real.log (sampleRatio lo 1 xs) := by
    intro xs hx
    have hp := sampleRatio_pos hlo zero_lt_one xs (by omega)
    have hb := sampleRatio_le_one hlo₁ le_rfl xs (by omega)
    linarith [Real.log_nonpos hp.le hb]
  have hall := boolExpectation_all_false (m + 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (fun xs => -Real.log (sampleRatio lo 1 xs)) hnonneg
  rw [sampleRatio_all_false, boolExpectation_neg] at hall
  have hlog : Real.log lo = -δ * R := Real.log_exp _
  rw [hlog] at hall
  have hmean : (1 / 2 : ℝ) ≤ ratioMean (1 / 2) lo 1 := by
    unfold ratioMean
    nlinarith
  have hmlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hmean
  have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  rw [hhalf] at hmlog
  norm_num only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hall
  unfold finiteGap
  dsimp only [lo] at *
  nlinarith

lemma highProbability_bounds (β R : ℝ) :
    0 ≤ highProbability β R ∧ highProbability β R ≤ 1 := by
  have he := Real.exp_pos (-β * R)
  unfold highProbability
  constructor
  · positivity
  · exact (div_le_one (by positivity)).mpr (by linarith)

lemma ratioMean_power (β δ R : ℝ) :
    ratioMean (highProbability β R) (Real.exp (-δ * R)) 1 =
      (1 + Real.exp (-(β + δ) * R)) / (1 + Real.exp (-β * R)) := by
  have he : Real.exp (-(β + δ) * R) =
      Real.exp (-β * R) * Real.exp (-δ * R) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  unfold ratioMean highProbability
  have hd : 1 + Real.exp (-β * R) ≠ 0 := by positivity
  field_simp
  ring

lemma log_ratioMean_power (β δ R : ℝ) :
    Real.log (ratioMean (highProbability β R) (Real.exp (-δ * R)) 1) =
      logNormalizer (β + δ) R - logNormalizer β R := by
  rw [ratioMean_power]
  unfold logNormalizer
  rw [Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by norm_num),
    Real.log_div (by positivity) (by norm_num)]
  ring

/-- The recursive quantity is exactly the downward bias of the usual log estimate. -/
theorem pathGap_eq_bias (β R : ℝ) (steps : List Rung) :
    pathGap β R steps = logNormalizer (β + totalIncrement steps) R -
      logNormalizer β R - expectedLogPath β R steps := by
  induction steps generalizing β with
  | nil => simp [pathGap, totalIncrement, expectedLogPath]
  | cons s rest ih =>
      rcases s with ⟨δ, m⟩
      simp only [pathGap, finiteGap, expectedLogPath, totalIncrement,
        List.map_cons, List.sum_cons, ih, log_ratioMean_power, add_assoc]
      ring

theorem pathGap_nonneg (β R : ℝ) (steps : List Rung) : 0 ≤ pathGap β R steps := by
  induction steps generalizing β with
  | nil => simp [pathGap]
  | cons s rest ih =>
      rcases s with ⟨δ, m⟩
      exact add_nonneg
        (finiteGap_nonneg m (highProbability_bounds β R).1
          (highProbability_bounds β R).2 (Real.exp_pos _) zero_lt_one)
        (ih (β + δ))

theorem ladder_lower_bound (m : ℕ) (rest : List Rung) {δ R : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) :
    (1 / 2 : ℝ) ^ (m + 1) * δ * R - Real.log 2 ≤
      pathGap 0 R ((δ, m) :: rest) := by
  have hfirst := prior_stage_lower_bound m hδ hR
  have hrest := pathGap_nonneg δ R rest
  simp only [pathGap, highProbability, neg_zero, zero_mul, Real.exp_zero,
    zero_add] at *
  norm_num only [show (1 : ℝ) + 1 = 2 by norm_num] at *
  linarith

/-- No finite ladder and prior-rung budget uniformly bound logarithmic bias. -/
theorem no_uniform_finite_ladder (m : ℕ) (rest : List Rung) {δ : ℝ}
    (hδ : 0 < δ) (B : ℝ) :
    ∃ R : ℝ, 0 < R ∧ B < pathGap 0 R ((δ, m) :: rest) := by
  let c : ℝ := (1 / 2 : ℝ) ^ (m + 1) * δ
  have hc : 0 < c := mul_pos (pow_pos (by norm_num) _) hδ
  let R : ℝ := (max B 0 + Real.log 2 + 1) / c
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hR : 0 < R := div_pos (by have := le_max_right B 0; linarith) hc
  refine ⟨R, hR, ?_⟩
  have h := ladder_lower_bound m rest hδ.le hR.le
  have hid : c * R = max B 0 + Real.log 2 + 1 := by
    dsimp [R]
    field_simp
  have hB := le_max_left B 0
  change c * R - Real.log 2 ≤ _ at h
  linarith

end Steppingstone
