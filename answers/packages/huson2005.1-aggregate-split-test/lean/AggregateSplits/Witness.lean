module

public import AggregateSplits.Site
public import AggregateSplits.FourPoint

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Classical ENNReal NNReal Topology
noncomputable section

namespace AggregateSplits

variable {E : Type*} [Fintype E] [DecidableEq E] {family : CompletionFamily E}

variable {Q : Type*} [Fintype Q]

theorem load_identity (I : Q → Fin 6 → E) (ω : Q → ℝ) (z : E → ℝ) :
    6 * (∑ e, loads I ω e * z e) = ∑ q, ω q * ∑ i, z (I q i) := by
  simp only [loads, div_mul_eq_mul_div, ← sum_div, mul_div_cancel₀ _ (show (6:ℝ) ≠ 0 by norm_num),
    sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  simp only [mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm]
  simp

theorem load_weights (I : Q → Fin 6 → E) (ω : Q → ℝ) (hw : weightsOn ω) :
    weightsOn (loads I ω) := by
  constructor
  · intro i
    exact div_nonneg (sum_nonneg fun q _ => mul_nonneg (hw.1 q)
      (sum_nonneg fun _ _ => by split <;> norm_num)) (by norm_num)
  · have he := load_identity I ω (fun _ => 1)
    simp only [mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul, hw.2] at he
    norm_num at he
    linarith

omit [DecidableEq E] in
theorem potential_symm (a x y : E → ℝ) (t : ℝ) : potential a t y x = potential a t x y := by
  refine sum_congr rfl fun i _ => ?_
  rw [show t*(y i-x i) = -t*(x i-y i) by ring, show -t*(y i-x i) = t*(x i-y i) by ring,
    add_comm]

theorem witness_error (a x y : E → ℝ) (C t B r : ℝ)
    (hc : 0 ≤ C) (ht : 0 < t) (hB : potential a t x y ≤ B)
    (hr : C*B ≤ Real.exp (t*r)) (I : Q → Fin 6 → E) (ω : Q → ℝ) (hw : admissible a C I ω) :
    (∑ q, ω q * gap (I q) x) - (∑ q, ω q * gap (I q) y) ≤ 6*r := by
  have hd := adaptive_budget _ _ _ _ _ _ _ _ (load_weights I ω hw.1) hc ht hw.2 hB hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 6))
  rw [discrepancy, load_identity I ω (fun e => |x e-y e|), ← sum_sub_distrib]
  exact sum_le_sum fun q _ => by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (gap_lipschitz _ _ _) (hw.1.1 q)

theorem witness_valid (a x μ : E → ℝ) (C t B r : ℝ) (hc : 0 ≤ C)
    (ht : 0 < t) (hB : potential a t x μ ≤ B) (hr : C*B ≤ Real.exp (t*r))
    (I : Q → Fin 6 → E) (h0 : ∀ q, gap (I q) μ ≤ 0) : ¬witnessed a C r I x := by
  rintro ⟨ω,hω,he⟩
  have h := witness_error a x μ C t B r hc ht hB hr I ω hω
  have hn : (∑ q, ω q * gap (I q) μ) ≤ 0 :=
    sum_nonpos fun q _ => mul_nonpos_of_nonneg_of_nonpos (hω.1.1 q) (h0 q)
  linarith

theorem witness_detect (a x μ : E → ℝ) (C t B r : ℝ) (hc : 0 ≤ C)
    (ht : 0 < t) (hB : potential a t x μ ≤ B) (hr : C*B ≤ Real.exp (t*r))
    (I : Q → Fin 6 → E) (ω : Q → ℝ) (hω : admissible a C I ω)
    (h1 : 12*r < ∑ q, ω q * gap (I q) μ) : witnessed a C r I x := by
  rw [potential_symm] at hB
  have h := witness_error a μ x C t B r hc ht hB hr I ω hω
  exact ⟨ω,hω,by linarith⟩

theorem quartet_test {E Q Ω : Type*} [Fintype E] [DecidableEq E] [Fintype Q] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (l : ℕ) (hl : 0 < l)
    (X : Fin l → Ω → E → ℝ) (μ : E → ℝ) (h : siteModel P X μ)
    (a : E → ℝ) (ha : weightsOn a) (t C r : ℝ) (ht : 0 < t) (hc : 0 < C)
    (I : Q → Fin 6 → E) :
    ((∀ q, gap (I q) μ ≤ 0) →
      prob P {z | witnessed a C r I (average X z)} ≤
        2*C * Real.exp (t^2/(8*l)-t*r)) ∧
    (∀ ω, admissible a C I ω → 12*r < ∑ q, ω q * gap (I q) μ →
      prob P {z | ¬witnessed a C r I (average X z)} ≤
        2*C * Real.exp (t^2/(8*l)-t*r)) := by
  let B := Real.exp (t*r)/C
  have hB : 0 < B := by unfold B; positivity
  have he : C * B ≤ Real.exp (t*r) := by unfold B; field_simp; exact le_rfl
  have hp : prob P {z | B < potential a t (average X z) μ} ≤
      2*C * Real.exp (t^2/(8*l)-t*r) := by
    refine (site_confidence P l hl X μ h a ha t B hB).trans_eq ?_
    unfold B
    rw [Real.exp_sub]
    field_simp
  constructor
  · intro h0
    exact (measureReal_mono (fun z hz => lt_of_not_ge fun h =>
      witness_valid a _ μ C t B r hc.le ht h he I h0 hz)).trans hp
  · intro ω hω h1
    exact (measureReal_mono (fun z hz => lt_of_not_ge fun h =>
      (show ¬witnessed a C r I (average X z) from hz) (witness_detect a _ μ C t B r hc.le ht h he I ω hω h1))).trans hp

theorem site_tree_test {T J Q Ω : Type*} [Fintype T] [DecidableEq T] [Fintype J]
    [Fintype Q] [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (l : ℕ) (hl : 0 < l) (X : Fin l → Ω → T × T → ℝ) (s : J → T → Bool) (b : J → ℝ)
    (h : siteModel P X (splitDistances s b)) (hb : compatibleSupport s b)
    (a : T × T → ℝ) (ha : weightsOn a) (C r : ℝ) (hc : 0 < C) (hr : 0 < r)
    (u v w z : Q → T) :
    prob P {x | witnessed a C r (fun q => quartet (u q) (v q) (w q) (z q)) (average X x)} ≤
      2*C * Real.exp (-2*l*r^2) := by
  have ht := (quartet_test P l hl X _ h a ha (4*l*r) C r (by positivity) hc
    (fun q => quartet (u q) (v q) (w q) (z q))).1 (fun _ => tree_four_point _ _ hb _ _ _ _)
  rw [show (4*(l:ℝ)*r)^2/(8*l)-4*l*r*r = -2*l*r^2 by field_simp; ring] at ht
  exact ht

end AggregateSplits
