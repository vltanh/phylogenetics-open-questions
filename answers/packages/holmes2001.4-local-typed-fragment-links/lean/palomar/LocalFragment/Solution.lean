import LocalFragment.Defs

open scoped BigOperators
open LocalFragment

namespace LocalFragmentChallenge

theorem marked_birth_balance (born deleted mark : ℝ) (n : ℕ)
    (positiveDeath : 0 < deleted) :
    let k := born / deleted
    (1 - k) * k ^ n * (born * mark) =
      (1 - k) * k ^ (n + 1) * mark * deleted := by
  dsimp
  rw [pow_succ]
  field_simp [ne_of_gt positiveDeath]

theorem emitting_row_sum {X C : Type*} [Fintype X] [Fintype C]
    [DecidableEq X] [DecidableEq C]
    (rho : ℝ) (next : X → X → ℝ) (stop : X → ℝ) (prior : C → ℝ)
    (params : ∀ x, (∑ y, next x y) + stop x = 1)
    (priorSum : ∑ c, prior c = 1) (state : X × C) :
    (∑ dest : X × C, expandMove rho next prior state dest) +
      (1 - rho) * stop state.1 = 1 := by
  have weighted :
      (∑ dest : X × C, (1 - rho) * next state.1 dest.1 * prior dest.2) =
        (1 - rho) * ∑ y, next state.1 y := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, priorSum, mul_one]
  unfold expandMove
  rw [Finset.sum_add_distrib, weighted]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [add_assoc, ← mul_add, params state.1, mul_one]
  ring

theorem shared_class_fragment {A C : Type*} [Fintype C]
    (rho : ℝ) (prior : C → ℝ) (emit : C → A → ℝ) (first : A) (remaining : List A) :
    (∑ c, prior c * emit c first *
      (remaining.map (fun a => rho * emit c a)).prod * (1 - rho)) =
      untypedBlock rho prior emit (first :: remaining) := by
  have product (c : C) :
      (remaining.map (fun a => rho * emit c a)).prod =
        rho ^ remaining.length * (remaining.map (emit c)).prod := by
    induction remaining with
    | nil => simp
    | cons a tail ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ, ih]
      ring
  unfold untypedBlock fragmentWeight
  simp only [List.length_cons, Nat.add_sub_cancel, List.map_cons, List.prod_cons, product,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem affine_gap_run (opening closing rho self : ℝ) (extra : ℕ) :
    expandedRun opening closing rho self extra =
      opening * closing * (1 - rho) * (continuation rho self) ^ extra := by
  have binomial := add_pow ((1 - rho) * self) rho extra
  unfold expandedRun continuation
  rw [add_comm rho, binomial, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [pow_succ, mul_pow]
  ring

theorem invert_gap_length_pgf (b alpha s h : ℝ)
    (lowerB : 0 ≤ b) (upperB : b < 1) (lowerAlpha : 0 ≤ alpha) (upperAlpha : alpha < 1)
    (lowerS : 0 ≤ s) (upperS : s < 1) (lowerH : 0 ≤ h) (upperH : h ≤ 1)
    (gapGeom : compounded b h = positiveGeom alpha s) :
    h = positiveGeom ((alpha - b) / (1 - b)) s := by
  have hb : 0 < 1 - b := sub_pos.mpr upperB
  have ba : 0 < 1 - b * h := by
    have h' : b * h ≤ b := mul_le_of_le_one_right lowerB upperH
    linarith
  have aa : 0 < 1 - alpha * s := by
    have h' : alpha * s ≤ alpha := mul_le_of_le_one_right lowerAlpha upperS.le
    linarith
  have cross := (div_eq_div_iff ba.ne' aa.ne').mp gapGeom
  have hden : 0 < (1 - b) - (alpha - b) * s := by
    have left : 0 < (1 - s) * (1 - b) := mul_pos (sub_pos.mpr upperS) hb
    have right : 0 ≤ s * (1 - alpha) := mul_nonneg lowerS (sub_nonneg.mpr upperAlpha.le)
    linarith
  have hden' : 0 < 1 - ((alpha - b) / (1 - b)) * s := by
    rw [div_mul_eq_mul_div, one_sub_div hb.ne']
    exact div_pos hden hb
  apply (eq_div_iff hden'.ne').2
  field_simp [hb.ne']
  linear_combination cross

theorem covariance_of_shared_rate {C : Type*} [Fintype C] (prior h : C → ℝ)
    (total : ∑ c, prior c = 1) :
    mixCovariance prior h = ∑ c, prior c * (h c - mixMean prior h) ^ 2 := by
  let m := mixMean prior h
  change (∑ c, prior c * h c ^ 2) - m ^ 2 = ∑ c, prior c * (h c - m) ^ 2
  symm
  calc
    _ = ∑ c, (prior c * h c ^ 2 - (2 * m) * (prior c * h c) + m ^ 2 * prior c) :=
      Finset.sum_congr rfl fun c _ => by ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, total]
      change (∑ c, prior c * h c ^ 2) - (2 * m) * m + m ^ 2 * 1 = _
      ring

end LocalFragmentChallenge
