import TBRAdjacency.Defs

namespace TBRAdjacency

/-- Lemma 2.1: an explicit strict bound on finitely many real numbers. -/
theorem finite_strict_bound {I : Type*} [Fintype I] (r : I → ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, r i < M := by
  classical
  refine ⟨(∑ i, |r i|) + 1, ?_, ?_⟩
  · have h : 0 ≤ ∑ i, |r i| := Finset.sum_nonneg (fun i _ => abs_nonneg (r i))
    linarith
  · intro i
    have h : |r i| ≤ ∑ j, |r j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (r j)) (Finset.mem_univ i)
    have hi := le_abs_self (r i)
    linarith

/-- Lemma 2.2: refine a finite exposed level set by any linear objective.
No uniform separation margin is assumed: it is constructed from finite ratios. -/
theorem refine_exposure {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    (w : I → E) (f g : E →ₗ[ℝ] ℝ) (c d : ℝ) (P Q : I → Prop)
    (hf : Exposes w f c P)
    (hg : ∀ i, P i → g (w i) ≤ d)
    (heq : ∀ i, P i → (g (w i) = d ↔ Q i)) :
    ∃ M : ℝ, 0 < M ∧ Exposes w (M • f + g) (M * c + d) (fun i => P i ∧ Q i) := by
  classical
  obtain ⟨M, hM, hb⟩ := finite_strict_bound (fun i => (g (w i) - d) / (c - f (w i)))
  refine ⟨M, hM, ?_⟩
  have outside (i : I) (hi : ¬P i) : (M • f + g) (w i) < M * c + d := by
    have hc : f (w i) < c := lt_of_le_of_ne (hf.1 i) (fun h => hi ((hf.2 i).mp h))
    have hpos : 0 < c - f (w i) := sub_pos.mpr hc
    have h := (div_lt_iff₀ hpos).mp (hb i)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    nlinarith
  constructor
  · intro i
    by_cases hi : P i
    · have hc := (hf.2 i).mpr hi
      have hd := hg i hi
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [hc]
      linarith
    · exact le_of_lt (outside i hi)
  · intro i
    by_cases hi : P i
    · have hc := (hf.2 i).mpr hi
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hc]
      constructor
      · intro h
        exact ⟨hi, (heq i hi).mp (by linarith)⟩
      · rintro ⟨_, hq⟩
        rw [(heq i hi).mpr hq]
    · constructor
      · intro h
        exact False.elim ((ne_of_lt (outside i hi)) h)
      · rintro ⟨hp, _⟩
        exact False.elim (hi hp)

end TBRAdjacency
