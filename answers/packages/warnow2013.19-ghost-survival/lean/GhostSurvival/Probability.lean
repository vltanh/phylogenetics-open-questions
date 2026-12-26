module
public import GhostSurvival.Scan

@[expose] public noncomputable section
namespace GhostSurvivalProof
open GhostSurvival Finset

open MeasureTheory
open scoped ENNReal

private lemma combine {Ω X : Type} [MeasurableSpace Ω] [Fintype X] [DecidableEq X] {m : ℕ}
    (μ : Measure Ω) (bad : Set Ω) (dates reported : Ω → Pair X → Fin m → ℝ)
    (truth : Pair X → ℝ → ℝ) (b δ h : ℝ) (u : ℕ) (β : ℝ≥0∞)
    (calibration : μ {ω | ¬ ((∀ p, outlierCount (dates ω) (reported ω) h p ≤ u) ∧
      ∃ p, ∀ i, b ≤ dates ω p i)} ≤ β)
    (dkw : ∀ p, μ {ω | ¬ ∀ t, |dateSurvival (dates ω) p t - truth p t| ≤ δ} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * m * δ^2)))
    (valid : ∀ ω, (∀ p, outlierCount (dates ω) (reported ω) h p ≤ u) →
      (∃ p, ∀ i, b ≤ dates ω p i) →
      (∀ p t, |dateSurvival (dates ω) p t - truth p t| ≤ δ) → ω ∉ bad) :
    μ bad ≤ β + (Fintype.card (Pair X) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-2 * m * δ^2)) := by
  let E := {ω | ¬ ((∀ p, outlierCount (dates ω) (reported ω) h p ≤ u) ∧
    ∃ p, ∀ i, b ≤ dates ω p i)}
  let F (p) := {ω | ¬ ∀ t, |dateSurvival (dates ω) p t - truth p t| ≤ δ}
  have fail : bad ⊆ E ∪ ⋃ p, F p := by
    intro ω hw
    by_contra out
    have noh : ω ∉ E ∧ ω ∉ ⋃ p, F p := not_or.mp out
    have good := not_not.mp (show ¬ ¬ ((∀ p, outlierCount (dates ω) (reported ω) h p ≤ u) ∧
      ∃ p, ∀ i, b ≤ dates ω p i) from noh.1)
    apply valid ω good.1 good.2 _ hw
    exact fun p => by_contra (fun bad => noh.2 (Set.mem_iUnion.mpr ⟨p,bad⟩))
  refine (measure_mono fail).trans ((measure_union_le _ _).trans (add_le_add calibration ?_))
  apply (measure_iUnion_fintype_le μ F).trans
  simpa only [F,sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun p _ => dkw p)

theorem false_positive_bound {Ω X : Type} [MeasurableSpace Ω] [Fintype X] [DecidableEq X]
    {m : ℕ} (μ : Measure Ω) (M : PureRoot X)
    (dates reported : Ω → Pair X → Fin m → ℝ) (cut : Ω → ℝ)
    (δ cap h : ℝ) (u : ℕ) (β : ℝ≥0∞) (clock : ∀ ω, Cutoff (reported ω) u h (cut ω))
    (modulus : ∀ p t, |M.native p (t+h) - M.native p t| ≤ cap*h)
    (calibration : μ {ω | ¬ ((∀ p, outlierCount (dates ω) (reported ω) h p ≤ u) ∧
      ∃ p, ∀ i, M.root ≤ dates ω p i)} ≤ β)
    (dkw : ∀ p, μ {ω | ¬ ∀ t, |dateSurvival (dates ω) p t - M.native p t| ≤ δ} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * m * δ^2))) :
    μ {ω | Rejects (reported ω) (cut ω) (errorAllowance δ cap h u m)} ≤
      β + (Fintype.card (Pair X) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-2 * m * δ^2)) := by
  apply combine μ _ dates reported M.native M.root δ h u β calibration dkw
  intro ω bound spans empirical
  exact calibrated_size M _ _ δ cap h (cut ω) u (clock ω) bound spans modulus empirical

theorem false_negative_bound {Ω X : Type} [MeasurableSpace Ω] [Fintype X] [DecidableEq X]
    {m : ℕ} (μ : Measure Ω) (hm : 0 < m) (A : BasalMixture X)
    (dates reported : Ω → Pair X → Fin m → ℝ) (cut : Ω → ℝ)
    (δ cap h : ℝ) (u : ℕ) (β : ℝ≥0∞) (clock : ∀ ω, Cutoff (reported ω) u h (cut ω))
    (cont : ∀ p, Continuous (mixedSurvival A p))
    (modulus : ∀ p t, |mixedSurvival A p (t+h) - mixedSurvival A p t| ≤ cap*h)
    (calibration : μ {ω | ¬ ((∀ p, outlierCount (dates ω) (reported ω) h p ≤ u) ∧
      ∃ p, ∀ i, A.base.root ≤ dates ω p i)} ≤ β)
    (dkw : ∀ p, μ {ω | ¬ ∀ t, |dateSurvival (dates ω) p t - mixedSurvival A p t| ≤ δ} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * m * δ^2)))
    (p q : Pair X) (hp : A.recipient ∉ p.val) (hq : A.recipient ∈ q.val)
    (t : ℝ) (ht : A.base.root ≤ t)
    (signal : let e := errorAllowance δ cap h u m
              8*e + A.base.native p A.base.root * A.total * ((e + cap*h + (u:ℝ)/m)/(1-A.total)) <
                crossProduct (mixedSurvival A) p q A.base.root t) :
    μ {ω | ¬ Rejects (reported ω) (cut ω) (errorAllowance δ cap h u m)} ≤
      β + (Fintype.card (Pair X) : ℝ≥0∞) * ENNReal.ofReal (2 * Real.exp (-2 * m * δ^2)) := by
  apply combine μ _ dates reported (mixedSurvival A) A.base.root δ h u β calibration dkw
  intro ω bound spans empirical
  exact fun hbad => hbad (mixture_power hm A _ _ δ cap h (cut ω) u (clock ω) bound spans
    cont modulus empirical p q hp hq t ht signal)

end GhostSurvivalProof
