module

public import JointGall.Model

set_option autoImplicit false

@[expose] public section

namespace JointGallProof

open JointGallDraft
open Finset

theorem finite_probability_upper_envelope
    (m₀ m₁ : Bool) (gamma t₀ t₁ eta : ℝ)
    (inheritance : gamma ∈ Set.Icc (0:ℝ) 1)
    (first : t₀ ∈ Set.Icc (0:ℝ) eta) (second : t₁ ∈ Set.Icc (0:ℝ) eta) :
    geneProbability m₀ m₁ gamma t₀ t₁ ≤
      saturatedProbability m₀ m₁ gamma + eta * (1 - saturatedProbability m₀ m₁ gamma)/3 := by
  have h := mul_le_mul_of_nonneg_left first.2 inheritance.1
  have k := mul_le_mul_of_nonneg_left second.2 (sub_nonneg.mpr inheritance.2)
  have i := mul_nonneg inheritance.1 first.1
  have j := mul_nonneg (sub_nonneg.mpr inheritance.2) second.1
  cases m₀ <;> cases m₁ <;>
    simp [geneProbability, saturatedProbability, treeProbability, matchMass] <;> linarith

theorem score_product_upper {I : Type*} [Fintype I]
    (exact upper : I → ℝ) (c : I → ℕ)
    (nonneg : ∀ i, 0 ≤ exact i) (bound : ∀ i, exact i ≤ upper i) :
    (∏ i, exact i ^ c i) ≤ ∏ i, upper i ^ c i := by
  exact prod_le_prod₀ (fun i _ => pow_nonneg (nonneg i) _)
    (fun i _ => pow_le_pow_left₀ (nonneg i) (bound i) _)

lemma log_ratio_bound {x y d : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x - y ≤ d*y) :
    Real.log x - Real.log y ≤ d := by
  rw [← Real.log_div hx.ne' hy.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hy]
  linarith

lemma tail_bounds (m : Bool) {t eta : ℝ} (ht : t ∈ Set.Icc (0:ℝ) eta) (he : eta ≤ 1) :
    0 ≤ treeProbability m t ∧ 0 ≤ matchMass m ∧
    treeProbability m t - matchMass m ≤ eta/3 ∧
    matchMass m - treeProbability m t ≤ 2*eta/3 := by
  obtain ⟨a,b⟩ := ht
  cases m <;> simp [treeProbability, matchMass] <;> constructor <;> first | linarith | constructor <;> linarith

lemma log_smoothing {x y epsilon d : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (e : epsilon ∈ Set.Ioc (0:ℝ) 1) (h : x - y ≤ d/3) :
    Real.log (smooth epsilon x) - Real.log (smooth epsilon y) ≤
      (1-epsilon)*d/epsilon := by
  have ep := e.1
  have ee := sub_nonneg.mpr e.2
  have lo : epsilon/3 ≤ smooth epsilon y := le_add_of_nonneg_right (mul_nonneg ee hy)
  refine log_ratio_bound (show 0 < epsilon/3+(1-epsilon)*x by positivity)
    (lt_of_lt_of_le (by positivity) lo) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left lo (show 0 ≤ (1-epsilon)*d/epsilon by positivity))
  have cancel : (1-epsilon)*d/epsilon * (epsilon/3) = (1-epsilon)*(d/3) := by
    field_simp
  rw [cancel, smooth, smooth, add_sub_add_left_eq_sub, ← mul_sub]
  exact mul_le_mul_of_nonneg_left h ee

theorem one_sided_gaps (m₀ m₁ : Bool) (gamma t₀ t₁ eta epsilon : ℝ)
    (inheritance : gamma ∈ Set.Icc (0:ℝ) 1)
    (first : t₀ ∈ Set.Icc (0:ℝ) eta) (second : t₁ ∈ Set.Icc (0:ℝ) eta)
    (tail : eta ≤ 1) (smoothing : epsilon ∈ Set.Ioc (0:ℝ) 1) :
    let a := Real.log (smooth epsilon (geneProbability m₀ m₁ gamma t₀ t₁))
    let b := Real.log (smooth epsilon (saturatedProbability m₀ m₁ gamma))
    a - b ≤ (1-epsilon)*eta/epsilon ∧ b - a ≤ 2*(1-epsilon)*eta/epsilon := by
  obtain ⟨p,q,u,v⟩ := tail_bounds m₀ first tail
  obtain ⟨r,s,w,z⟩ := tail_bounds m₁ second tail
  have g := inheritance.1
  have j := sub_nonneg.mpr inheritance.2
  have t := first.1.trans first.2
  have f := add_nonneg (mul_nonneg g p) (mul_nonneg j r)
  have l := add_nonneg (mul_nonneg g q) (mul_nonneg j s)
  constructor
  · exact log_smoothing f l t smoothing (by
      unfold geneProbability saturatedProbability
      linarith only [mul_le_mul_of_nonneg_left u g, mul_le_mul_of_nonneg_left w j])
  · rw [show 2*(1-epsilon)*eta = (1-epsilon)*(2*eta) by ring]
    exact log_smoothing l f (show 0 ≤ 2*eta by positivity) smoothing (by
      unfold geneProbability saturatedProbability
      linarith only [mul_le_mul_of_nonneg_left v g, mul_le_mul_of_nonneg_left z j])

theorem finite_smoothed_log_gap
    (m₀ m₁ : Bool) (gamma t₀ t₁ eta epsilon : ℝ)
    (inheritance : gamma ∈ Set.Icc (0:ℝ) 1)
    (first : t₀ ∈ Set.Icc (0:ℝ) eta) (second : t₁ ∈ Set.Icc (0:ℝ) eta)
    (tail : eta ≤ 1) (smoothing : epsilon ∈ Set.Ioc (0:ℝ) 1) :
    |Real.log (smooth epsilon (geneProbability m₀ m₁ gamma t₀ t₁)) -
      Real.log (smooth epsilon (saturatedProbability m₀ m₁ gamma))| ≤
        2*(1-epsilon)*eta/epsilon := by
  obtain ⟨p,q⟩ := one_sided_gaps m₀ m₁ gamma t₀ t₁ eta epsilon inheritance first second tail smoothing
  have e := sub_nonneg.mpr smoothing.2
  have d := smoothing.1
  have t := first.1.trans first.2
  have z : 0 ≤ (1-epsilon)*eta/epsilon := by positivity
  rw [abs_le, show 2 * (1-epsilon) * eta / epsilon =
    2 * ((1-epsilon)*eta/epsilon) by ring]
  rw [show 2 * (1-epsilon) * eta / epsilon =
    2 * ((1-epsilon)*eta/epsilon) by ring] at q
  constructor <;> linarith

theorem total_smoothed_log_gap {I : Type*} [Fintype I]
    (c finite limiting : I → ℝ) (D : ℝ)
    (counts : ∀ i, 0 ≤ c i)
    (uniform : ∀ i, |Real.log (finite i) - Real.log (limiting i)| ≤ D) :
    |logScore c finite - logScore c limiting| ≤ (∑ i, c i) * D := by
  rw [logScore, logScore, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [← mul_sub, abs_mul, abs_of_nonneg (counts i)]
  exact mul_le_mul_of_nonneg_left (uniform i) (counts i)

theorem finite_grid_regret (bestFinite chosenFinite bestLimit gridLimit error gridError : ℝ)
    (upper : bestFinite ≤ bestLimit + error)
    (grid : bestLimit ≤ gridLimit + gridError)
    (lower : gridLimit - error ≤ chosenFinite) :
    bestFinite - chosenFinite ≤ 2*error + gridError := by
  linarith

theorem fixed_backbone_witness_ratio :
    (((1:ℚ)/30)^7 * ((29:ℚ)/60)^23 * ((14:ℚ)/15)^2) /
      (((1:ℚ)/30)^9 * ((29:ℚ)/60)^18 * ((14:ℚ)/15)^5) =
        (20511149:ℚ)/702464 := by
  norm_num

end JointGallProof
