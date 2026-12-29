module
public import YuleRates.Monotonicity
@[expose] public noncomputable section
namespace YuleRates
open Filter Set

lemma derivative_limit_zero (f f' : ℝ → ℝ) (L D : ℝ)
    (hf : ∀ t ≥ 0, HasDerivAt f (f' t) t)
    (hL : Tendsto f atTop (nhds L)) (hD : Tendsto f' atTop (nhds D)) : D = 0 := by
  have H (n : ℕ) : ∃ c : ℝ, (n:ℝ) < c ∧ c < (n:ℝ)+1 ∧
      f' c = f ((n:ℝ)+1)-f n := by
    obtain ⟨c,hc,heq⟩ := exists_hasDerivAt_eq_slope f f'
      (show (n:ℝ) < (n:ℝ)+1 by linarith)
      (fun t ht => (hf t ((Nat.cast_nonneg n).trans ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => hf t ((Nat.cast_nonneg n).trans ht.1.le))
    exact ⟨c,hc.1,hc.2,by simpa using heq⟩
  choose c hlow hhigh heq using H
  have hnat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hctop : Tendsto c atTop atTop := tendsto_atTop_mono (fun n => (hlow n).le) hnat
  have hplus : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) hnat
  have hzero : Tendsto (fun n => f' (c n)) atTop (nhds 0) := by
    have he : (fun n => f' (c n)) = (fun n : ℕ => f ((n:ℝ)+1)-f n) := funext heq
    rw [he]
    simpa only [Function.comp_def,sub_self] using (hL.comp hplus).sub (hL.comp hnat)
  exact tendsto_nhds_unique (hD.comp hctop) hzero

lemma monotone_half_limit (f : ℝ → ℝ) (hm : MonotoneOn f (Ici 0))
    (B : ℝ) (hb : ∀ t ≥ 0, f t ≤ B) :
    ∃ L, Tendsto f atTop (nhds L) := by
  have hmono : Monotone (rightExt f) := by
    intro s t hst
    exact hm (le_max_right _ _) (le_max_right _ _) (max_le_max hst le_rfl)
  have hbound : BddAbove (range (rightExt f)) := by
    refine ⟨B,?_⟩
    rintro z ⟨t,rfl⟩
    exact hb _ (le_max_right _ _)
  have heq : rightExt f =ᶠ[atTop] f := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simp only [rightExt,max_eq_left ht]
  exact ⟨⨆ t, rightExt f t,(tendsto_atTop_ciSup hmono hbound).congr' heq⟩

lemma trajectory_limits (r : ℝ) (hr : 0 < r) (x e : ℝ → ℝ) (h : Trajectory r x e) :
    ∃ X E : ℝ, 0 ≤ X ∧ 0 ≤ E ∧ E ≤ 1/3 ∧
      Tendsto x atTop (nhds X) ∧ Tendsto e atTop (nhds E) ∧
      biasFlow r X E = 0 ∧ tieFlow X E = 0 := by
  have hm := monotone_accuracy r hr x e h
  have hneg : MonotoneOn (fun t => -x t) (Ici 0) := by
    intro s hs t ht hst
    have hh := hm.1.antitoneOn hs ht hst
    unfold accuracy at hh
    linarith
  obtain ⟨N,hN⟩ := monotone_half_limit (fun t => -x t) hneg 0
    (fun t ht => by linarith [bias_positive r x e h t ht])
  obtain ⟨E,hE⟩ := monotone_half_limit e hm.2.monotoneOn (1/3)
    (fun t ht => (tie_lt_third r x e h t ht).le)
  have hX : Tendsto x atTop (nhds (-N)) := by simpa only [neg_neg] using hN.neg
  have hx0 : 0 ≤ -N := ge_of_tendsto hX (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (bias_positive r x e h t ht).le)
  have he0 : 0 ≤ E := ge_of_tendsto hE (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (h.probabilities t ht).1)
  have he1 : E ≤ 1/3 := le_of_tendsto hE (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    exact (tie_lt_third r x e h t ht).le)
  have hdx : Tendsto (fun t => biasFlow r (x t) (e t)) atTop (nhds (biasFlow r (-N) E)) := by
    unfold biasFlow
    exact (hE.sub tendsto_const_nhds).mul hX
  have hde : Tendsto (fun t => tieFlow (x t) (e t)) atTop (nhds (tieFlow (-N) E)) := by
    unfold tieFlow
    exact (((tendsto_const_nhds.sub (tendsto_const_nhds.mul hE)).add
      (tendsto_const_nhds.mul (hE.pow 2))).sub (hX.pow 2)).div_const 2
  exact ⟨-N,E,hx0,he0,he1,hX,hE,
    derivative_limit_zero x _ _ _ h.dx hX hdx,
    derivative_limit_zero e _ _ _ h.de hE hde⟩

lemma subcritical_limits (r : ℝ) (hr : 0 < r) (hc : r < 1/6)
    (x e : ℝ → ℝ) (h : Trajectory r x e) :
    converges x (base r) ∧ converges e (2*r) := by
  obtain ⟨X,E,hX0,hE0,hE1,hX,hE,hb,ht⟩ := trajectory_limits r hr x e h
  have hp := base_parameters r hr hc
  have hlow : base r ≤ X := ge_of_tendsto hX (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    have hh := subcritical_cone r hr hc x e h t ht
    dsimp only [zShift,yShift] at hh
    linarith)
  have hXp : 0 < X := hp.1.trans_le hlow
  have heq : E = 2*r := by
    unfold biasFlow at hb
    rcases mul_eq_zero.mp hb with hz | hz
    · linarith
    · exact False.elim (hXp.ne' hz)
  have hxeq : X = base r := by
    rw [heq] at ht
    unfold tieFlow at ht
    nlinarith [hp.2.1]
  exact ⟨by simpa only [converges,hxeq] using hX,by simpa only [converges,heq] using hE⟩

lemma critical_and_above_limits (r : ℝ) (hr : 1/6 ≤ r)
    (x e : ℝ → ℝ) (h : Trajectory r x e) :
    converges x 0 ∧ converges e (1/3) := by
  obtain ⟨X,E,hX0,hE0,hE1,hX,hE,hb,ht⟩ := trajectory_limits r (by linarith) x e h
  have hxeq : X = 0 := by
    by_contra hn
    have hXp : 0 < X := lt_of_le_of_ne hX0 (Ne.symm hn)
    have heq : E = 2*r := by
      unfold biasFlow at hb
      rcases mul_eq_zero.mp hb with hz | hz
      · linarith
      · exact False.elim (hXp.ne' hz)
    have heq' : E = 1/3 := by linarith
    rw [heq'] at ht
    unfold tieFlow at ht
    nlinarith
  have heeq : E = 1/3 := by
    rw [hxeq] at ht
    unfold tieFlow at ht
    have he : (E-1/3)*(E-1) = 0 := by nlinarith
    rcases mul_eq_zero.mp he with hz | hz <;> linarith
  exact ⟨by simpa only [converges,hxeq] using hX,by simpa only [converges,heeq] using hE⟩

lemma zero_trajectory_unique (x e : ℝ → ℝ) (h : Trajectory 0 x e)
    (u : ℝ) (hu : 0 ≤ u) : x u = 1 ∧ e u = 0 := by
  have hm : MonotoneOn x (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t ht => (h.dx t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (h.dx t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(h.dx t ht.le).deriv]
      simpa only [biasFlow,mul_zero,sub_zero] using
        mul_nonneg (h.probabilities t ht.le).1 (bias_positive 0 x e h t ht.le).le
  have hlo : 1 ≤ x u := by simpa only [h.x0] using hm (by simp) hu hu
  have he := h.probabilities u hu
  rw [abs_of_pos (bias_positive 0 x e h u hu)] at he
  constructor <;> linarith

end YuleRates
