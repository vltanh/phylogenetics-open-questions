module

public import LikelihoodMST.Grid

@[expose] public noncomputable section

namespace LikelihoodMST

/-- Doubly stochastic completion by row and column deficits. Paper `lem:fill`. -/
theorem fill_deficits {A : Type} [Fintype A] (L : A → A → ℝ)
    (hn : ∀ a b, 0 ≤ L a b) (hr : ∀ a, ∑ b, L a b ≤ 1) (hc : ∀ b, ∑ a, L a b ≤ 1) :
    (∀ a b, L a b ≤ completeRows L a b) ∧
    (∀ a, Law (completeRows L a)) ∧ (∀ b, ∑ a, completeRows L a b = 1) := by
  let r := fun a => 1 - ∑ b, L a b
  let c := fun b => 1 - ∑ a, L a b
  let t := ∑ a, r a
  have hr0 (a : A) : 0 ≤ r a := sub_nonneg.mpr (hr a)
  have hc0 (b : A) : 0 ≤ c b := sub_nonneg.mpr (hc b)
  have ht : 0 ≤ t := Finset.sum_nonneg fun i _ => hr0 i
  have htotal : ∑ b, c b = t := by
    simp only [t, c, r, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
  have restore (f : A → ℝ) (hf : ∀ i, 0 ≤ f i) (hs : ∑ i, f i = t) (i : A) :
      f i * t / t = f i := by
    by_cases hz : t = 0
    · have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hf j)).1
        (hs.trans hz) i (Finset.mem_univ _)
      simp [hi]
    exact mul_div_cancel_right₀ _ hz
  have hle (a b : A) : L a b ≤ completeRows L a b :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (hr0 a) (hc0 b)) ht)
  refine ⟨hle, fun a => ⟨fun b => (hn a b).trans (hle a b), ?_⟩, fun b => ?_⟩
  · change ∑ b, (L a b + r a * c b / t) = 1
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, htotal,
      restore r hr0 rfl a]
    simp [r]
  · change ∑ a, (L a b + r a * c b / t) = 1
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
      mul_comm (∑ a, r a) (c b), restore c hc0 htotal b]
    simp [c]

private theorem smoothed_column {E U : Type} [Fintype E] [Fintype U]
    (a s : U → E → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2)
    (ha : ∀ u e, 0 ≤ a u e) (hp : 0 < ∑ u, ∏ e, a u e)
    (hs : ∀ u e, (1 - δ) * a u e ≤ s u e) :
    0 < (∑ u, ∏ e, s u e) ∧ -Real.log (∑ u, ∏ e, s u e) ≤
      -Real.log (∑ u, ∏ e, a u e) + 2 * Fintype.card E * δ := by
  have hd : 0 < 1 - δ := by linarith only [hδ']
  have hprob : (1 - δ) ^ Fintype.card E * (∑ u, ∏ e, a u e) ≤ ∑ u, ∏ e, s u e := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    calc
      _ = ∏ e, ((1 - δ) * a u e) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      _ ≤ ∏ e, s u e := Finset.prod_le_prod₀
        (fun e _ => mul_nonneg hd.le (ha u e)) (fun e _ => hs u e)
  have hpos := mul_pos (pow_pos hd (Fintype.card E)) hp
  have hlog : -Real.log (1 - δ) ≤ 2 * δ := by
    have hi : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
      apply (inv_le_iff_one_le_mul₀ hd).2
      linarith only [mul_le_mul_of_nonneg_right hδ' hδ]
    linarith only [hi, Real.one_sub_inv_le_log_of_pos hd]
  refine ⟨hpos.trans_le hprob, ?_⟩
  have hmono := Real.log_le_log hpos hprob
  rw [Real.log_mul (pow_pos hd _).ne' hp.ne', Real.log_pow] at hmono
  linarith only [hmono, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (Fintype.card E))]

private theorem fitting_budget {C x y ξ m : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (hm : 0 < m) (hD : x ≤ ξ / 2) (hK : y ≤ ξ / (8*m)) :
    (1 + x) * (C + y) ≤ (1 + ξ) * C + ξ / (4*m) := by
  calc
    _ ≤ (1 + x) * (C + ξ / (8*m)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hK C) (by positivity)
    _ ≤ (1 + ξ / 2) * (C + ξ / (8*m)) :=
      mul_le_mul_of_nonneg_right (add_le_add_right hD 1) (by positivity)
    _ ≤ (1 + ξ) * C + ξ / (4*m) := by
      have hscale : ξ / (4*m) = 2 * (ξ / (8*m)) := by
        field_simp
        ring
      have hh : 0 ≤ ξ / (8*m) := by positivity
      linarith only [hscale, mul_nonneg hξ hC, hh, mul_le_mul_of_nonneg_right hξ' hh]

/-- Smoothing and mesh bound on the sum over assignments. Paper `lem:fit`. -/
theorem fit_component {E U J : Type} [Fintype E] [Fintype U] [Fintype J] [DecidableEq E]
    (a s b : J → U → E → ℝ) (δ η ξ m : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) (hm : 0 < m)
    (hD : 16 * η * Fintype.card E ≤ ξ)
    (hK : 16 * δ * Fintype.card J * Fintype.card E ≤ ξ/m)
    (ha : ∀ j u e, 0 ≤ a j u e)
    (hφ : ∀ j, 0 < (∑ u, ∏ e, a j u e) ∧ (∑ u, ∏ e, a j u e) ≤ 1)
    (hs : ∀ j u e, (1-δ) * a j u e ≤ s j u e ∧ s j u e ≤ 1)
    (h1 : ∀ j, (∑ u, ∏ e, s j u e) ≤ 1)
    (hb : ∀ j u e, ∃ z, 0 ≤ z ∧ z ≤ s j u e ∧ s j u e - z ≤ η / 2 * min z (1-z) ∧ z ≤ b j u e)
    (hcut : ∀ j e, (∑ u, ∏ i ∈ Finset.univ.erase e, s j u i) ≤ 1) :
    (∀ j, 0 < (∑ u, ∏ e, b j u e)) ∧
    (∑ j, -Real.log (∑ u, ∏ e, b j u e)) ≤
      (1+ξ) * (∑ j, -Real.log (∑ u, ∏ e, a j u e)) + ξ/(4*m) := by
  have hcard : 4 * η * Fintype.card E ≤ 1 := by linarith only [hD, hξ']
  have hd : 0 ≤ 1 - δ := by linarith only [hδ']
  have hcol (j : J) : 0 < (∑ u, ∏ e, b j u e) ∧
      -Real.log (∑ u, ∏ e, b j u e) ≤ (1 + 8 * η * Fintype.card E) *
        (-Real.log (∑ u, ∏ e, a j u e) + 2 * Fintype.card E * δ) := by
    obtain ⟨hpos, hlog⟩ := smoothed_column (a j) (s j) δ hδ hδ' (ha j) (hφ j).1
      (fun u e => (hs j u e).1)
    have hs0 (u : U) (e : E) : 0 ≤ s j u e ∧ s j u e ≤ 1 :=
      ⟨(mul_nonneg hd (ha j u e)).trans (hs j u e).1, (hs j u e).2⟩
    have hmesh (u : U) (e : E) :
        s j u e * (1 - 2 * η * (1 - s j u e)) ≤ b j u e := by
      obtain ⟨z, hz, hzs, hgap, hzb⟩ := hb j u e
      exact (mesh_entry _ z η hz hzs (hs j u e).2 hη hη' hgap).trans hzb
    obtain ⟨hbpos, hround⟩ := rounded_column (s j) (b j) η hη hcard hs0 hmesh hpos (h1 j) (hcut j)
    exact ⟨hbpos, hround.trans (mul_le_mul_of_nonneg_left hlog (by positivity))⟩
  refine ⟨fun j => (hcol j).1, ?_⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (hcol j).2)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have hC : 0 ≤ ∑ j, -Real.log (∑ u, ∏ e, a j u e) := Finset.sum_nonneg fun j _ =>
    neg_nonneg.mpr (Real.log_nonpos (hφ j).1.le (hφ j).2)
  refine hsum.trans (fitting_budget hC (by positivity) hξ hξ' hm ?_ ?_)
  · linarith only [hD]
  · field_simp at hK ⊢
    linarith only [hK]

end LikelihoodMST
