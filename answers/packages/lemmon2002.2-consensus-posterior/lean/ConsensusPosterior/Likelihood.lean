import ConsensusPosterior.Defs

noncomputable section
open scoped BigOperators Topology
open Filter

namespace ConsensusPosterior

theorem good_formula (x : ℝ) :
    goodLikelihood x = (1-x) * (4*x^4 + 3*x^3 + 7*x^2 + x + 1) / 256 := by
  norm_num [goodLikelihood, pruning, transition, splitPattern, Fin.sum_univ_succ]
  <;> ring

theorem bad_formula (x : ℝ) :
    badLikelihood x = (1-x)^2 * (4*x^3 + x^2 + 2*x + 1) / 256 := by
  norm_num [badLikelihood, pruning, transition, crossPattern, Fin.sum_univ_succ]
  <;> ring

theorem likelihood_gap (x : ℝ) :
    goodLikelihood x - badLikelihood x = x^2 * (1-x) * (x^2+1) / 32 := by
  rw [good_formula, bad_formula]
  ring

theorem likelihood_order {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    0 < badLikelihood x ∧ badLikelihood x < goodLikelihood x := by
  have hs : 0 < 1-x := sub_pos.mpr hx1
  have hb : 0 < badLikelihood x := by rw [bad_formula]; positivity
  have hg : 0 < goodLikelihood x - badLikelihood x := by
    rw [likelihood_gap]
    positivity
  exact ⟨hb, sub_pos.mp hg⟩

theorem exact_likelihoods :
    goodLikelihood (1/2) = 31/4096 ∧ badLikelihood (1/2) = 11/4096 := by
  norm_num [good_formula, bad_formula]

private theorem integral_affine (l u A B : ℝ) :
    (∫ x in l..u, A+B*x) = (u-l)*(A+B*(l+u)/2) := by
  have hadd := intervalIntegral.integral_add
    (f := fun _ : ℝ => A) (g := fun x : ℝ => B * x)
    (μ := MeasureTheory.volume) (a := l) (b := u)
    intervalIntegrable_const ((continuous_const.mul continuous_id).intervalIntegrable l u)
  calc
    _ = (∫ _ : ℝ in l..u, A) + (∫ x in l..u, B * x) := hadd
    _ = _ := by
      have hmul : (∫ x in l..u, B * x) = B * (∫ x in l..u, x) :=
        intervalIntegral.integral_const_mul B (id : ℝ → ℝ)
      rw [intervalIntegral.integral_const, hmul, integral_id]
      simp only [smul_eq_mul]
      ring

theorem mean_transition_on {l u : ℝ} (hlu : l ≠ u) (a b : Base) :
    meanTransitionOn l u a b = transition ((l+u)/2) a b := by
  have hne : u-l ≠ 0 := sub_ne_zero.mpr (Ne.symm hlu)
  unfold meanTransitionOn transition
  by_cases hab : a = b
  · simp only [hab, if_true]
    have he : (fun x : ℝ => (1+3*x)/4) = fun x => (1/4:ℝ)+(3/4)*x := by
      funext x; ring
    rw [he, integral_affine]
    field_simp [hne]
    <;> ring
  · simp only [hab, if_false]
    have he : (fun x : ℝ => (1-x)/4) = fun x => (1/4:ℝ)+(-1/4)*x := by
      funext x; ring
    rw [he, integral_affine]
    field_simp [hne]
    <;> ring

theorem mean_transition (a b : Base) : meanTransition a b = transition (1/2) a b := by
  have h := mean_transition_on (l:=0) (u:=1) (by norm_num) a b
  simpa [meanTransitionOn, meanTransition] using h

theorem evidence_eq_pruning (s : Fin 4 → Base) :
    evidence s = pruning (fun _ => (1/2:ℝ)) s := by
  simp only [evidence, pruning, mean_transition]

theorem box_evidence_eq_pruning {l u : ℝ} (hlu : l ≠ u) (s : Fin 4 → Base) :
    boxEvidence l u s = pruning (fun _ => (l+u)/2) s := by
  simp only [boxEvidence, pruning, mean_transition_on hlu]

theorem integrated_posterior :
    evidence splitPattern / (evidence splitPattern + 2*evidence crossPattern) = 31/53 := by
  rw [evidence_eq_pruning, evidence_eq_pruning]
  change goodLikelihood (1/2) / (goodLikelihood (1/2) + 2*badLikelihood (1/2)) = _
  rw [exact_likelihoods.1, exact_likelihoods.2]
  norm_num

theorem posterior_between {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    1/3 < posterior0 x ∧ posterior0 x < 1 := by
  obtain ⟨hb, hba⟩ := likelihood_order hx hx1
  have ha : 0 < goodLikelihood x := lt_trans hb hba
  have hd : 0 < goodLikelihood x + 2*badLikelihood x := by positivity
  constructor
  · rw [posterior0, lt_div_iff₀ hd]
    linarith
  · rw [posterior0, div_lt_one hd]
    linarith

theorem posterior_at_saturation : posterior0 0 = 1/3 := by
  norm_num [posterior0, good_formula, bad_formula]

theorem posterior_saturation_limit :
    Tendsto posterior0 (𝓝[>] (0:ℝ)) (𝓝 (1/3:ℝ)) := by
  have hg : Continuous goodLikelihood := by
    rw [show goodLikelihood = (fun x : ℝ => (1-x) * (4*x^4 + 3*x^3 + 7*x^2 + x + 1) / 256) from funext good_formula]
    fun_prop
  have hb : Continuous badLikelihood := by
    rw [show badLikelihood = (fun x : ℝ => (1-x)^2 * (4*x^3 + x^2 + 2*x + 1) / 256) from funext bad_formula]
    fun_prop
  have hc : ContinuousAt posterior0 0 := by
    apply hg.continuousAt.div
      (hg.continuousAt.add (continuousAt_const.mul hb.continuousAt))
    norm_num [good_formula, bad_formula]
  simpa only [posterior_at_saturation] using hc.tendsto.mono_left nhdsWithin_le_nhds

end ConsensusPosterior
