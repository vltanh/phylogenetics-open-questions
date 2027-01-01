module

public import ContinuousLikelihood.Concentration
public import ContinuousLikelihood.Ratio
public import ContinuousLikelihood.Change

@[expose] public noncomputable section

namespace ContinuousLikelihood

/-- Bounded log-likelihood slack cannot protect the smaller model under local separation. -/
theorem local_alternative {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (p q : Law Ω) (M : Set (Law Ω)) (C W : ℝ) (hk : 0 < k)
    (hp : ∀ y, 0 < p y) (hq : ProbabilityLaw q) (hpos : ∀ y, 0 < q y)
    (hchi : ∑ y, q y ^ 2 / p y ≤ 1 + C / k)
    (hm : ∀ z ∈ M, ProbabilityLaw z ∧
      8 * (Fintype.card Ω : ℝ) + 2 * W + 2 ≤ k * tv q z ^ 2) :
    Real.exp (-C) / 4 ≤ independentMass (k := k) p
      {x | Real.exp W * score M x < likelihood q x} := by
  classical
  let E := {x : Fin k → Ω | residual q x ≤ 2 * k * (Fintype.card Ω : ℝ)}
  have bot := transfer_event p q hp C hk hchi E (residual_mass q hq hpos hk)
  apply bot.trans
  have inside : E ⊆ {x : Fin k → Ω | Real.exp W * score M x < likelihood q x} := by
    intro x hx
    have hq' : 0 < likelihood q x := Finset.prod_pos (fun _ _ => hpos _)
    have b : score M x ≤ Real.exp (-W-1) * likelihood q x := by
      by_cases h : M.Nonempty
      · let : Nonempty M := h.to_subtype
        apply csSup_le (Set.range_nonempty _)
        rintro _ ⟨z, rfl⟩
        obtain ⟨hz, htv⟩ := hm _ z.2
        refine (residual_ratio q z.1 hq hz hpos hk x).trans
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hq'.le)
        change residual q x ≤ 2 * k * (Fintype.card Ω : ℝ) at hx
        have kn : (0 : ℝ) < k := by exact_mod_cast hk
        have bnd : 2 * residual q x / k ≤ 4 * (Fintype.card Ω : ℝ) :=
          (div_le_iff₀ kn).mpr (by linarith)
        linarith
      · have hem : Set.range (fun z : M => likelihood z.1 x) = ∅ := by
          ext y
          exact ⟨fun ⟨z, _⟩ => (h ⟨z.1, z.2⟩).elim, fun he => he.elim⟩
        rw [score, hem, Real.sSup_empty]
        exact mul_nonneg (Real.exp_pos _).le hq'.le
    change Real.exp W * score M x < likelihood q x
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le)
    rw [← mul_assoc, ← Real.exp_add]
    exact mul_lt_of_lt_one_left hq' (Real.exp_lt_one_iff.mpr (by linarith))
  unfold independentMass
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ (fun _ _ hx => inside hx))
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => (hp _).le)

end ContinuousLikelihood
