import TerminalReduction.Model

open scoped BigOperators
open MeasureTheory
open scoped Classical

namespace TerminalReductionDraft
open TerminalReduction

variable {v w n : ℕ} {base : GeneTree v n} {full : GeneTree w n}

theorem exterior_cost_offset (E : PendantExpansion base full)
    (hb : IsBinaryTree base) (hf : IsBinaryTree full) (r : Edge base) :
    rootScore (E.liftEdge r) = rootScore r + (w-v)/2 := by
  sorry

theorem interior_roots_excluded (E : PendantExpansion base full)
    (hb : IsBinaryTree base) (hf : IsBinaryTree full)
    (r : Edge full) (hr : ¬ E.retained r) :
    rootScore (E.liftEdge E.stemEdge) < rootScore r := by
  sorry

theorem retained_quartet_classes (E : PendantExpansion base full)
    (hb : IsBinaryTree base) (hf : IsBinaryTree full)
    (r : Edge base) (Q : Quartet n) (s : Split) :
    classes (E.liftEdge r) Q s = (classes r Q s).image (fun x => x.map E.keep) := by
  sorry

theorem survival_union_bound (s : ℝ) (hs : 0 ≤ s ∧ s ≤ 1) (m : ℕ) :
    1 - (1-s)^m ≤ (m : ℝ) * s := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp := pow_le_one₀ (sub_nonneg.mpr hs.2) (show 1 - s ≤ 1 by linarith [hs.1]) (n := m)
    rw [pow_succ, Nat.cast_succ]
    nlinarith [hs.1]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem terminal_uniform_margin (M : BoundaryModel Ω n) (S : Quartet n → Split)
    (h : BoundaryLaws M S) (Q : Quartet n) :
    survivalProduct M Q * uniformCoefficient M Q ≤ sensitiveMargin M Q := by
  have comp (x : Ω) : badPresence M x Q ≤ survivalProduct M Q * badMixed M x Q := by
    by_cases hd : M.duplicated x
    · have bound : presence M Q x ≤
          ∏ i : Fin 4, (M.count x (Q i) : ℝ) * M.survival (Q i) := by
        apply Finset.prod_le_prod₀
        · intro i _
          have hs := h.survivalValid (Q i)
          exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hs.2) (by linarith [hs.1]))
        · intro i _
          have hs := h.survivalValid (Q i)
          exact survival_union_bound _ ⟨hs.1.le,hs.2⟩ _
      rw [Finset.prod_mul_distrib] at bound
      simp only [badPresence, badMixed, hd, ite_true, survivalProduct]
      exact (mul_le_mul_of_nonneg_left bound (show 0 ≤ total M x by unfold total; positivity)).trans_eq
        (by ring)
    · simp [badPresence, badMixed, hd]
  have hi := integral_mono (h.presenceIntegrable Q)
    ((h.mixedIntegrable Q).const_mul (survivalProduct M Q)) comp
  rw [integral_const_mul] at hi
  unfold uniformCoefficient sensitiveMargin
  linarith

theorem survival_sensitive_expectation (M : BoundaryModel Ω n) (S : Quartet n → Split)
    (h : BoundaryLaws M S) (Q : Quartet n) :
    (∫ x, lower M Q x ∂M.law) = sensitiveMargin M Q := by
  let _ := h.probability
  let g : Ω → ℝ := fun x => if M.good Q x then 1 else 0
  let b : Ω → ℝ := fun x => if M.duplicated x ∧ M.sufficientlyRetained Q x then total M x else 0
  have hg : Integrable g M.law :=
    (integrable_const (1 : ℝ)).indicator (h.goodMeasurable Q)
  have hb : Integrable b M.law := by
    have eq : b = fun x => g x - lower M Q x := by
      funext x
      simp [g,b,lower]
    rw [eq]
    exact hg.sub (h.lowerIntegrable Q)
  have first : (∫ x, g x ∂M.law) = M.p₀ * M.pathSurvival Q * survivalProduct M Q := by
    change (∫ x, Set.indicator {x | M.good Q x} (fun _ => (1 : ℝ)) x ∂M.law) = _
    rw [integral_indicator (h.goodMeasurable Q), setIntegral_const]
    simpa [Measure.real] using h.goodProbability Q
  have second : (∫ x, b x ∂M.law) = ∫ x, badPresence M x Q ∂M.law := h.thinningLaw Q
  change (∫ x, g x - b x ∂M.law) = _
  rw [integral_sub hg hb, first, second]
  rfl

theorem lower_square_bound (M : BoundaryModel Ω n) (S : Quartet n → Split)
    (h : BoundaryLaws M S) (Q : Quartet n) (x : Ω) :
    (lower M Q x)^2 ≤ (total M x)^2 := by
  by_cases hg : M.good Q x
  · simp only [lower, hg, h.goodDisjoint x Q hg, false_and, ite_false, ite_true, sub_zero]
    exact pow_le_pow_left₀ zero_le_one (h.goodPositive x Q hg) _
  · simp only [lower, hg, ite_false]
    split <;> simp [sq_nonneg]

theorem simultaneous_iid_margin_bound (M : BoundaryModel Ω n) (S : Quartet n → Split)
    (h : BoundaryLaws M S) (k : ℕ) (hk : 0 < k)
    (positive : ∀ Q, 0 < sensitiveMargin M Q) :
    ((Measure.pi (fun _ : Fin k => M.law)) {xs | marginFailure M xs}).toReal ≤
      ∑ Q : Quartet n, (∫ x, (total M x)^2 ∂M.law) /
        ((k : ℝ) * (sensitiveMargin M Q)^2) := by
  sorry

end TerminalReductionDraft
