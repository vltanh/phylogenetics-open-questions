module

public import ContinuousLikelihood.Concentration
public import ContinuousLikelihood.Ratio
public import ContinuousLikelihood.Change

@[expose] public noncomputable section

namespace ContinuousLikelihood

/-- Bounded log-likelihood slack cannot protect the smaller model under local separation.  Paper `lem:local`. -/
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

/-- A reset mixture beats an entire separated collection of fits with
a probability controlled by the squared reset parameter. Paper `ext:exact`. -/
theorem mixture_obstruction {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k : ℕ}
    (p v : Law Ω) (M : Set (Law Ω)) (z a W : ℝ) (hk : 0 < k)
    (hp : ProbabilityLaw p) (hv : ProbabilityLaw v) (hpos : ∀ y, 0 < p y)
    (hz : 0 ≤ z) (hz' : z < 1) (ha : 0 ≤ a)
    (hsize : 8 * (Fintype.card Ω : ℝ) + 2 * W + 2 ≤ k * (a * z) ^ 2)
    (hm : ∀ r ∈ M, ProbabilityLaw r ∧
      a * z ≤ tv (fun y => (1 - z) * p y + z * v y) r) :
    Real.exp (-(k * z ^ 2 * ∑ y, (v y - p y) ^ 2 / p y)) / 4 ≤
      independentMass (k := k) p {x | Real.exp W * score M x <
        likelihood (fun y => (1 - z) * p y + z * v y) x} := by
  let q : Law Ω := fun y => (1 - z) * p y + z * v y
  have pos (y : Ω) : 0 < q y :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hz') (hpos y))
      (mul_nonneg hz (hv.1 y))
  have hq : ProbabilityLaw q := by
    refine ⟨fun y => (pos y).le, ?_⟩
    simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hv.2]
    ring
  apply local_alternative p q M _ W hk hpos hq pos
  · have eq (y : Ω) : q y ^ 2 / p y = p y + 2 * z * (v y - p y) +
        z ^ 2 * ((v y - p y) ^ 2 / p y) := by
      dsimp [q]
      have hn := (hpos y).ne'
      field_simp
      ring
    simp_rw [eq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hv.2, hp.2]
    have hn : (k : ℝ) ≠ 0 := by positivity
    apply le_of_eq
    field_simp
    ring
  · intro r hr
    have sep := (hm r hr).2
    exact ⟨(hm r hr).1, hsize.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg ha hz) sep 2) (Nat.cast_nonneg _))⟩

end ContinuousLikelihood
