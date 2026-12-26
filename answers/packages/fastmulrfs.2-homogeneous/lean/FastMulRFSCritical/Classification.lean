module
public import FastMulRFSCritical.Criterion

@[expose] public noncomputable section
open Filter Topology
namespace FastMulRFSCritical

variable {Ω T : Type} [Fintype Ω]

/-- Only threatened rivals require comparison with a witnessed candidate.
This allows a constrained search with additional data-dependent splits. -/
theorem consistencyCriterion {Ω T : Type} [Fintype Ω] [Fintype T]
    (μ : Law Ω) (u : T → Ω → ℝ) (select : List Ω → T) (t : T)
    (trueAvail : ∃ w, Available u select t w ∧ 0 < avg μ (fun x => ind (w x)))
    (dom : ∀ r, r ≠ t → meanGap μ u t r ≤ 0 →
      ∃ b w, Available u select b w ∧ 0 < avg μ (fun x => ind (w x)) ∧
        meanGap μ u r b ≤ 0 ∧ 0 < avg μ (fun x => (u b x - u t x)^2)) :
    Consistent μ select t ↔ ∀ r, r ≠ t → 0 < meanGap μ u t r := by
  constructor
  · intro hc r hr
    by_contra! h
    obtain ⟨b,w,ha,hw,hb,hv⟩ := dom r hr h
    have ge : 0 ≤ meanGap μ u b t := by
      simp only [meanGap, LL.avg_sub] at h hb ⊢
      linarith
    rcases ge.eq_or_lt with e|g
    · exact tieObstruction μ u select t b w ha hw e.symm hv hc
    have he := exclusion μ u select t b w ha hw g
    exact zero_ne_one (tendsto_nhds_unique he hc)
  · obtain ⟨w,a,p⟩ := trueAvail
    exact strictConsistency μ u select t w a p

theorem dominanceExclusion {Ω T : Type} [Fintype Ω]
    (μ : Law Ω) (u : T → Ω → ℝ) (select : List Ω → T) (t r : T)
    (h : meanGap μ u t r < 0)
    (dom : ∃ b w, Available u select b w ∧ 0 < avg μ (fun x => ind (w x)) ∧
      meanGap μ u r b ≤ 0) :
    Tendsto (fun n => chance μ n (fun xs => select xs = t)) atTop (𝓝 0) := by
  obtain ⟨b,w,a,p,d⟩ := dom
  apply exclusion μ u select t b w a p
  simp only [meanGap, LL.avg_sub] at d h ⊢
  linarith

end FastMulRFSCritical
