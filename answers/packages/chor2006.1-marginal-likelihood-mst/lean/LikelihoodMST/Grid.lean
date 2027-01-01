module

public import LikelihoodMST.Defs

@[expose] public noncomputable section

namespace LikelihoodMST

/-- Pointwise bound after flooring a transition entry. Paper `lem:matrix`. -/
theorem mesh_entry (a b η : ℝ) (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1)
    (hη : 0 ≤ η) (hsmall : η ≤ 1) (hgap : a - b ≤ η / 2 * min b (1-b)) :
    a * (1 - 2 * η * (1-a)) ≤ b := by
  have hcomp : 1 - b ≤ 2 * (1 - a) := by
    have h := hgap.trans (mul_le_mul_of_nonneg_left (min_le_right b (1-b)) (by positivity))
    linarith only [h, mul_le_mul_of_nonneg_right hsmall (sub_nonneg.mpr (hba.trans ha))]
  have hmin : min b (1-b) ≤ 2 * min a (1-a) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact min_le_min (by linarith only [hb, hba]) hcomp
  have hstep : a - b ≤ η * min a (1-a) := by
    linarith only [hgap, mul_le_mul_of_nonneg_left hmin hη]
  have hprod : min a (1-a) ≤ 2 * a * (1-a) := by
    linarith only [mul_le_mul_of_nonneg_right (min_le_left a (1-a)) (sub_nonneg.mpr ha),
      mul_le_mul_of_nonneg_right (min_le_right a (1-a)) (hb.trans hba)]
  linarith only [hstep, mul_le_mul_of_nonneg_left hprod hη]

private theorem prod_one_sub_lower_bound {E : Type} (z : E → ℝ)
    (hz : ∀ e, 0 ≤ z e ∧ z e ≤ 1) (s : Finset E) :
    1 - ∑ e ∈ s, z e ≤ ∏ e ∈ s, (1 - z e) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    rw [Finset.sum_insert he, Finset.prod_insert he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hz e).2))
    have hs : 0 ≤ ∑ i ∈ s, z i := Finset.sum_nonneg fun i _ => (hz i).1
    linarith only [mul_nonneg (hz e).1 hs]

private theorem edge_deficit {E U : Type} [Fintype E] [Fintype U] [DecidableEq E]
    (a : U → E → ℝ) (ha : ∀ u e, 0 ≤ a u e ∧ a u e ≤ 1) (e : E)
    (hcut : (∑ u, ∏ i ∈ Finset.univ.erase e, a u i) ≤ 1) :
    (∑ u, (∏ i, a u i) * (1 - a u e)) ≤
      min (∑ u, ∏ i, a u i) (1 - ∑ u, ∏ i, a u i) := by
  apply le_min
  · refine Finset.sum_le_sum fun u _ => mul_le_of_le_one_right
      (Finset.prod_nonneg fun i _ => (ha u i).1) (sub_le_self _ (ha u e).1)
  · rw [le_sub_iff_add_le, ← Finset.sum_add_distrib]
    refine le_trans (Finset.sum_le_sum ?_) hcut
    intro u _
    have heu : a u e * (2 - a u e) ≤ 1 := by
      linarith only [sq_nonneg (1 - a u e)]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ e)]
    have hnonneg : 0 ≤ ∏ i ∈ Finset.univ.erase e, a u i :=
      Finset.prod_nonneg fun i _ => (ha u i).1
    linarith only [mul_le_of_le_one_right hnonneg heu]

private theorem grid_log_loss {φ ψ r : ℝ} (hp : 0 < φ) (h1 : φ ≤ 1)
    (hr : 0 ≤ r) (hr1 : 4 * r ≤ 1) (hψ : φ - 2 * r * min φ (1-φ) ≤ ψ) :
    0 < ψ ∧ -Real.log ψ ≤ (1 + 8 * r) * -Real.log φ := by
  let t := 2 * r * min φ (1-φ) / φ
  have hφ := sub_nonneg.mpr h1
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg (by positivity) (le_min hp.le hφ)) hp.le
  have ht : t ≤ 2 * r :=
    (div_le_iff₀ hp).2 (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  have hhalf : t ≤ 1 / 2 := by linarith only [ht, hr1]
  have ht1 : 0 < 1 - t := by linarith only [hhalf]
  have hprob : φ * (1 - t) ≤ ψ := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']
    exact hψ
  have hbound : t ≤ 4 * r * (1-φ) := by
    rcases le_total φ (1/2) with hsmall | hlarge
    · have hc : 1 ≤ 2 * (1-φ) := by linarith only [hsmall]
      linarith only [ht, mul_le_mul_of_nonneg_left hc hr]
    · have hi : 1 / φ ≤ 2 := (div_le_iff₀ hp).2 (by linarith only [hlarge])
      calc
        t = 2 * r * (1-φ) * (1 / φ) := by
          dsimp [t]
          rw [min_eq_right (by linarith only [hlarge] : 1 - φ ≤ φ), mul_one_div]
        _ ≤ 2 * r * (1-φ) * 2 := mul_le_mul_of_nonneg_left hi (by positivity)
        _ = 4 * r * (1-φ) := by ring
  have hlog : -Real.log (1 - t) ≤ 2 * t := by
    have hi : (1 - t)⁻¹ ≤ 1 + 2 * t := by
      apply (inv_le_iff_one_le_mul₀ ht1).2
      linarith only [mul_le_mul_of_nonneg_right hhalf ht0]
    linarith only [hi, Real.one_sub_inv_le_log_of_pos ht1]
  refine ⟨(mul_pos hp ht1).trans_le hprob, ?_⟩
  have hmono := Real.log_le_log (mul_pos hp ht1) hprob
  rw [Real.log_mul hp.ne' ht1.ne'] at hmono
  linarith only [hmono, hlog, hbound, mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hr]

/-- Loss control from edge deletion and the entry estimates. Paper `lem:matrix`. -/
theorem rounded_column {E U : Type} [Fintype E] [Fintype U]
    (a b : U → E → ℝ) (η : ℝ) (hη : 0 ≤ η) (hD : 4 * η * Fintype.card E ≤ 1)
    (ha : ∀ u e, 0 ≤ a u e ∧ a u e ≤ 1)
    (hb : ∀ u e, a u e * (1 - 2 * η * (1 - a u e)) ≤ b u e)
    (hp : 0 < ∑ u, ∏ e, a u e) (h1 : (∑ u, ∏ e, a u e) ≤ 1)
    [DecidableEq E]
    (hcut : ∀ e, (∑ u, ∏ i ∈ Finset.univ.erase e, a u i) ≤ 1) :
    0 < (∑ u, ∏ e, b u e) ∧
      -Real.log (∑ u, ∏ e, b u e) ≤
        (1 + 8 * η * Fintype.card E) * -Real.log (∑ u, ∏ e, a u e) := by
  let M := fun u => ∏ i, a u i
  let φ := ∑ u, M u
  have hsum : (∑ u, ∑ e, M u * (1 - a u e)) ≤ Fintype.card E * min φ (1-φ) := by
    rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact Finset.sum_le_sum fun e _ => edge_deficit a ha e (hcut e)
  let z := fun u e => 2 * η * (1 - a u e)
  have hz (u : U) (e : E) : 0 ≤ z u e ∧ z u e ≤ 1 := by
    have hd : (1 : ℝ) ≤ Fintype.card E := Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨e⟩)
    have hsmall : 2 * η ≤ 1 := by
      linarith only [hD, hη, mul_le_mul_of_nonneg_left hd hη]
    exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr (ha u e).2),
      (mul_le_of_le_one_right (by positivity) (sub_le_self _ (ha u e).1)).trans hsmall⟩
  have hrow (u : U) : M u - 2 * η * (∑ e, M u * (1 - a u e)) ≤ ∏ e, b u e := by
    have hM : 0 ≤ M u := Finset.prod_nonneg fun i _ => (ha u i).1
    calc
      _ = M u * (1 - ∑ e, z u e) := by
        simp only [z, ← Finset.mul_sum]
        ring
      _ ≤ M u * ∏ e, (1 - z u e) :=
        mul_le_mul_of_nonneg_left (prod_one_sub_lower_bound (z u) (hz u) _) hM
      _ = ∏ e, a u e * (1 - z u e) := (Finset.prod_mul_distrib).symm
      _ ≤ ∏ e, b u e := Finset.prod_le_prod₀
        (fun e _ => mul_nonneg (ha u e).1 (sub_nonneg.mpr (hz u e).2)) (fun e _ => hb u e)
  have hprob := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hrow u)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hprob
  rw [mul_assoc 8]
  refine grid_log_loss hp h1 (by positivity) (by rwa [← mul_assoc]) ?_
  refine le_trans ?_ hprob
  linarith only [mul_le_mul_of_nonneg_left hsum hη]

end LikelihoodMST
