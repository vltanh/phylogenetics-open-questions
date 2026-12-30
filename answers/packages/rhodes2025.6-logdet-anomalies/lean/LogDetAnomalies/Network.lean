module

public import LogDetAnomalies.Hazard
public import LogDetAnomalies.Phase

@[expose] public section

noncomputable section

namespace LogDetAnomalies

/-- Both actual parental switchings have the same displayed rooted triple. -/
theorem literal_network_display :
    (∀ route : Bool, ∃ v : Fin 7,
      ancestor route v 0 ∧ ancestor route v 1 ∧ ¬ancestor route v 2) ∧
    ¬displaysPair 0 2 1 ∧ ¬displaysPair 1 2 0 := by
  unfold displaysPair ancestor
  decide

/-- The explicit seven-vertex network is acyclic and has the advertised degree pattern. -/
theorem literal_network_edges :
    (∀ e ∈ networkEdges, e.2.val < e.1.val) ∧
    (∀ v : Fin 7,
      ((networkEdges.filter (fun e => e.2 = v)).card,
        (networkEdges.filter (fun e => e.1 = v)).card) =
      if v = 6 then (0,2) else if v = 4 then (2,1)
      else if v = 3 ∨ v = 5 then (1,2) else (1,0)) ∧
    (∀ v : Fin 7, ancestor true 6 v ∧ ancestor false 6 v) := by
  unfold ancestor
  decide

theorem routing_weights {q alpha : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    0 ≤ discordantRouting q alpha ∧ 0 ≤ q - discordantRouting q alpha ∧
      0 ≤ 1 - q - discordantRouting q alpha ∧
      (q - discordantRouting q alpha) + (1 - q - discordantRouting q alpha) +
        2 * discordantRouting q alpha = 1 := by
  have hz := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha1) hq0) (sub_nonneg.mpr hq1)
  have hd := mul_nonneg hq0 (add_nonneg ha0 (mul_nonneg (sub_nonneg.mpr ha1) hq0))
  have hn := mul_nonneg (sub_nonneg.mpr hq1)
    (add_nonneg ha0 (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hq1)))
  dsimp [discordantRouting]
  refine ⟨hz, ?_, ?_, ?_⟩ <;> nlinarith

theorem physical_transforms_positive (c : Clock) (r : Rates) {s q alpha : ℝ}
    (hs : 0 < s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    0 < sisterTransform (coefficients c r s) q alpha ∧
      0 < crossTransform (coefficients c r s) q := by
  let p := coefficients c r s
  obtain ⟨hO0,hOC,hCD,hON,hCb,hDb,hNb,hv0,hv1,hE0,hE1,hK⟩ :=
    physical_coefficients c r hs
  obtain ⟨hz,hd,hn,hw⟩ := routing_weights hq0 hq1 ha0 ha1
  obtain ⟨hB,_⟩ := early_bounds hs r.stem_pos c.tau_hybrid
  have hB0 : 0 ≤ p.B := by
    have hp := mul_pos (sub_pos.mpr hv1) (Real.exp_pos (-s * c.hybrid))
    dsimp [p, coefficients] at hp ⊢
    linarith
  have hD := mul_le_mul_of_nonneg_left (hOC.trans hCD).le hd
  have hN := mul_le_mul_of_nonneg_left hON.le hn
  have hmix : p.O ≤ (q - discordantRouting q alpha) * p.D +
      (1 - q - discordantRouting q alpha) * p.N + 2 * discordantRouting q alpha * p.O := by
    dsimp [p] at *
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hmix hv0.le
  have hvO := mul_pos hv0 hO0
  have hc := mul_nonneg hq0 (sub_nonneg.mpr hOC.le)
  constructor
  · dsimp [sisterTransform, p]
    nlinarith
  · dsimp [crossTransform, p]
    nlinarith

theorem jc_determinant (x : ℝ) : Matrix.det (jcMatrix x) = x ^ 3 / 256 := by
  rw [Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply, jcMatrix, Fin.succAbove, Fin.castSucc, Fin.succ]
  ring

theorem jc_logdet (x : ℝ) (hx : 0 < x) : populationLogDet x = jcDistance x := by
  unfold populationLogDet jcDistance
  rw [jc_determinant, Real.log_div (pow_ne_zero _ (ne_of_gt hx)) (by norm_num), Real.log_pow]
  norm_num [Real.log_div]; ring

theorem jc_order_iff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    jcDistance y < jcDistance x ↔ x < y := by
  have hlog := Real.log_lt_log_iff hx hy
  unfold jcDistance
  constructor
  · intro h
    apply hlog.mp
    linarith
  · intro h
    have hl := hlog.mpr h
    linarith

theorem network_anomaly_iff (c : Clock) (r : Rates) {s q alpha : ℝ}
    (hs : 0 < s) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ha0 : 0 ≤ alpha) (ha1 : alpha ≤ 1) :
    let p := coefficients c r s
    populationLogDet (crossTransform p q) < populationLogDet (sisterTransform p q alpha) ↔
      contrast (endpoint0 p) (endpoint1 p) ((1 - alpha) * curvature p) q < 0 := by
  obtain ⟨hw,hx⟩ := physical_transforms_positive c r hs hq0 hq1 ha0 ha1
  dsimp
  rw [jc_logdet _ hx, jc_logdet _ hw, jc_order_iff hw hx, ← routing_identity]
  exact sub_neg.symm

end LogDetAnomalies
