import EvolutionaryDistortion.Mixtures

noncomputable section
namespace EvolutionaryDistortion

variable {J : Type*} [Fintype J] [Nonempty J]

/-- Every positive clock shift of every nonstar three-leaf tree detects mixed rates. -/
theorem mixed_rate_shift_obstruction (M : RateMixture J)
    (hmix : ∃ i j, M.rate i ≠ M.rate j) (s t c : ℝ)
    (hs : 0 < s) (hst : s < t) (hc : 0 < c) :
    Ultra3 (cherry s t) ∧ Ultra3 (cherry (s+c) (t+c)) ∧
    (∀ i, 0 < cherry s t i ∧ 0 < cherry (s+c) (t+c) i) ∧
    tropical (cherry (s+c) (t+c)) (cherry s t)=0 ∧
    0 < hilbert (M.mass ∘ cherry (s+c) (t+c)) (M.mass ∘ cherry s t) := by
  have hder : ∀ x, HasDerivAt (fun x => M.profile (x+c)-M.profile x)
      (M.effective (x+c)-M.effective x) x := by
    intro x
    simpa using ((profile_derivative M (x+c)).comp x ((hasDerivAt_id x).add_const c)).fun_sub
      (profile_derivative M x)
  have hanti : StrictAnti (fun x => M.profile (x+c)-M.profile x) := by
    apply strictAnti_of_deriv_neg
    intro x
    rw [(hder x).deriv]
    exact sub_neg.mpr (effective_strictAnti M hmix (by linarith : x<x+c))
  have hgap := hanti hst
  refine ⟨cherry_ultra hs.le hst.le,
    cherry_ultra (by linarith) (by linarith), ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i=0 <;> simp [cherry, hi] <;> constructor <;> linarith
  · rw [tropical_cherries_full]
    have h : (s+c-s)-(t+c-t)=0 := by ring
    rw [h, abs_zero]
  · rw [hilbert_logKernel, map_cherry, map_cherry, tropical_cherries_full]
    change 0 < |(M.profile (s+c)-M.profile s)-(M.profile (t+c)-M.profile t)|
    exact abs_pos.mpr (by linarith)

theorem invariant_at_log (a : ℝ) (ha : 0 < a) :
    invariantKernel (Real.log a)=(1+1/a)/2 := by
  simp [invariantKernel, Real.exp_neg, Real.exp_log ha, one_div]

theorem collapse_distance_exact :
    tropical (cherry (Real.log 2) (Real.log 4))
      (cherry (Real.log (20/7)) (Real.log 8))=Real.log (7/5) := by
  rw [tropical_cherries_full]
  have heq : (Real.log (2 : ℝ)-Real.log (20/7))-(Real.log 4-Real.log 8)=Real.log (7/5) := by
    calc
      _ = Real.log ((2 : ℝ)/(20/7))-Real.log (4/8) := by
        rw [Real.log_div (by norm_num : (2 : ℝ)≠0) (by norm_num : ((20 : ℝ)/7)≠0),
          Real.log_div (by norm_num : (4 : ℝ)≠0) (by norm_num : (8 : ℝ)≠0)]
      _ = Real.log (((2 : ℝ)/(20/7))/(4/8)) :=
        (Real.log_div (by norm_num) (by norm_num)).symm
      _ = Real.log (7/5) := by congr 1 <;> norm_num
  rw [heq, abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ)<7/5))]

/-- A strictly positive three-leaf witness defeats the uncalibrated lower bound. -/
theorem uncalibrated_collapse :
    let u := cherry (Real.log 2) (Real.log 4)
    let v := cherry (Real.log (20/7)) (Real.log 8)
    Ultra3 u ∧ Ultra3 v ∧ (∀ i, 0 < u i ∧ 0 < v i) ∧
      0 < tropical u v ∧ hilbert (invariantKernel ∘ u) (invariantKernel ∘ v)=0 := by
  dsimp
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h4 : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have h20 : 0 < Real.log ((20 : ℝ)/7) := Real.log_pos (by norm_num)
  have h8 : 0 < Real.log (8 : ℝ) := Real.log_pos (by norm_num)
  have h24 : Real.log (2 : ℝ) < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have h208 : Real.log ((20 : ℝ)/7) < Real.log 8 := Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨cherry_ultra h2.le h24.le, cherry_ultra h20.le h208.le, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i=0 <;> simp [cherry, hi] <;> constructor <;> assumption
  · rw [tropical_cherries_full]
    have hlog : Real.log ((20 : ℝ)/7)+Real.log 4 < Real.log 8+Real.log 2 := by
      rw [← Real.log_mul (by norm_num : ((20 : ℝ)/7)≠0) (by norm_num : (4 : ℝ)≠0),
        ← Real.log_mul (by norm_num : (8 : ℝ)≠0) (by norm_num : (2 : ℝ)≠0)]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    exact abs_pos.mpr (by linarith)
  · have hp : invariantKernel ∘ cherry (Real.log 2) (Real.log 4)=cherry (3/4) (5/8) := by
      rw [map_cherry, invariant_at_log 2 (by norm_num), invariant_at_log 4 (by norm_num)]
      norm_num
    have hq : invariantKernel ∘ cherry (Real.log (20/7)) (Real.log 8)=
        (fun i => (9/10)*cherry (3/4) (5/8) i) := by
      rw [map_cherry, invariant_at_log (20/7) (by norm_num), invariant_at_log 8 (by norm_num)]
      funext i
      by_cases hi : i=0 <;> norm_num [cherry, hi]
    rw [hp, hq]
    apply hilbert_scale_self _ _ (9/10) (by norm_num)
    intro i
    by_cases hi : i=0 <;> norm_num [cherry, hi]

end EvolutionaryDistortion
