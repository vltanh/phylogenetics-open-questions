import EvolutionaryDistortion.Noise

noncomputable section
open Set
namespace EvolutionaryDistortion

theorem gamma_derivative (α t : ℝ) (hα : 0 < α) (ht : 0 ≤ t) :
    HasDerivAt (gammaProfile α) (α/(α+t)) t := by
  have hbase : 0 < 1+t/α := by positivity
  have h := (((hasDerivAt_id t).div_const α).const_add 1).log (ne_of_gt hbase)
  have hd : HasDerivAt (gammaProfile α) (α*((1/α)/(1+t/α))) t := by
    change HasDerivAt (fun y => α * Real.log (1 + y / α)) (α * ((1 / α) / (1 + t / α))) t
    simpa only [id_eq] using h.const_mul α
  apply hd.congr_deriv
  field_simp [ne_of_gt hα, ne_of_gt hbase, ne_of_gt (add_pos_of_pos_of_nonneg hα ht)]
  <;> ring

theorem gamma_effective_antitone (α : ℝ) (hα : 0 < α) :
    AntitoneOn (fun t => α/(α+t)) (Ici 0) := by
  intro s hs t _ hst
  exact div_le_div_of_nonneg_left hα.le (add_pos_of_pos_of_nonneg hα (Set.mem_Ici.mp hs))
    (by linarith : α + s ≤ α + t)

theorem gamma_secants (α L H : ℝ) (hα : 0 < α) (hL : 0 ≤ L) (hLH : L<H) :
    SecantBounds (gammaProfile α) L H (α/(α+H)) (α/(α+L)) := by
  apply (secants_iff_derivatives (gammaProfile α) (fun t => α/(α+t)) L H _ _ hLH
    (fun t ht => gamma_derivative α t hα (hL.trans ht.1))).mpr
  intro t ht
  exact ⟨gamma_effective_antitone α hα (hL.trans ht.1) (hL.trans hLH.le) ht.2,
    gamma_effective_antitone α hα hL (hL.trans ht.1) ht.1⟩

theorem gamma_calibration_iff (α L H a b : ℝ) (hα : 0<α) (hL : 0≤L)
    (hLH : L<H) (ha : 0≤a) (hb : 0≤b) :
    Calibration3 (gammaProfile α) L H a b ↔ a≤α/(α+H) ∧ α/(α+L)≤b := by
  have hmono : MonotoneOn (gammaProfile α) (Icc L H) := by
    intro s hs t ht hst
    have h := (gamma_secants α L H hα hL hLH s t hs.1 hst ht.2).1
    have hH : 0 ≤ H := hL.trans hLH.le
    have hrate : 0 ≤ α/(α+H) := by positivity
    have hp := mul_nonneg hrate (sub_nonneg.mpr hst)
    linarith
  rw [calibration_iff_secants _ L H a b hL ha hb hmono,
    secants_iff_derivatives _ (fun t => α/(α+t)) L H a b hLH
      (fun t ht => gamma_derivative α t hα (hL.trans ht.1))]
  constructor
  · intro h
    exact ⟨(h H ⟨hLH.le, le_rfl⟩).1, (h L ⟨le_rfl, hLH.le⟩).2⟩
  · rintro ⟨haH, hLb⟩ t ht
    exact ⟨haH.trans (gamma_effective_antitone α hα (hL.trans ht.1)
      (hL.trans hLH.le) ht.2),
      (gamma_effective_antitone α hα hL (hL.trans ht.1) ht.1).trans hLb⟩

/-- Saturation holds with positive pair distances, common diameter and fixed tropical gap one. -/
theorem gamma_positive_saturation (α ε : ℝ) (hα : 0<α) (hε : 0<ε) :
    ∃ u v : Fin 3 → ℝ, Ultra3 u ∧ Ultra3 v ∧
      (∀ i, 0<u i ∧ 0<v i) ∧ finiteMax u=finiteMax v ∧ tropical u v=1 ∧
      hilbert (gammaKernel α ∘ u) (gammaKernel α ∘ v)<ε := by
  let T := α/ε+1
  have hT : 0<T := by dsimp [T]; positivity
  have hrate : α/(α+T)<ε := by
    apply (div_lt_iff₀ (by linarith : 0<α+T)).mpr
    have hcancel : ε*(α/ε)=α := by field_simp [ne_of_gt hε]
    have hprod : 0<ε*α := mul_pos hε hα
    dsimp [T]
    nlinarith
  refine ⟨cherry T (T+2), cherry (T+1) (T+2),
    cherry_ultra hT.le (by linarith), cherry_ultra (by linarith) (by linarith), ?_, ?_, ?_, ?_⟩
  · intro i
    have hOne : 0 < T + 1 := by linarith
    have hTwo : 0 < T + 2 := by linarith
    by_cases hi : i = 0 <;> simp [cherry, hi, hT, hOne, hTwo]
  · rw [cherry_max (by linarith : T≤T+2), cherry_max (by linarith : T+1≤T+2)]
  · rw [tropical_cherries]
    have h : T-(T+1)= -1 := by ring
    norm_num [h]
  · rw [hilbert_logKernel]
    have hfun : logKernel (gammaKernel α)=gammaProfile α := by
      funext t
      simp [logKernel, gammaKernel]
    rw [hfun, map_cherry, map_cherry, tropical_cherries]
    have h := gamma_secants α T (T+1) hα hT.le (by linarith)
      T (T+1) le_rfl (by linarith) le_rfl
    have hnon : gammaProfile α T ≤ gammaProfile α (T+1) := by
      have hr : 0≤α/(α+(T+1)) := by positivity
      have hp := mul_nonneg hr (show 0≤(T+1)-T by linarith)
      linarith [h.1]
    rw [abs_of_nonpos (sub_nonpos.mpr hnon)]
    nlinarith [h.2]

end EvolutionaryDistortion
