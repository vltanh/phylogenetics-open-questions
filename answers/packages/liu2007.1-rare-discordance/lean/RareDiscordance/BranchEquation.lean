module

public import RareDiscordance.ClockLayers

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace RareDiscordance


variable {X : Type*} [Fintype X] {q : X → X → ℕ} {p : X → ℝ} {L : ℕ}

lemma decay_power (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-s) ^ n)
      (-(Real.exp (-t) ^ n * n)) t := by
  refine (((hasDerivAt_id' t).fun_neg.exp).fun_pow n).congr_deriv ?_
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

lemma bernstein_flux (L k : ℕ) (hk : k ≤ L) (t : ℝ) :
    HasDerivAt (fun s : ℝ => bernstein L k (Real.exp (-s)))
      (arriving L (Real.exp (-t)) k - flux L (Real.exp (-t)) k) t := by
  have h₁ := (((hasDerivAt_id' t).fun_neg.exp).const_sub 1).fun_pow k
  refine ((h₁.fun_mul (decay_power (L - k) t)).mul_const ↑(L.choose k)).congr_deriv ?_
  simp only [flux, bernstein]
  cases k with
  | zero => simp [arriving]
  | succ k =>
    have hb : (↑(L.choose (k + 1)) : ℝ) * (k + 1 : ℕ) =
        ↑(L.choose k) * ↑(L - k : ℕ) := by exact_mod_cast Nat.choose_succ_right_eq L k
    rw [arriving, flux, bernstein, Nat.succ_sub_one,
      show L - k = (L - (k + 1)) + 1 by omega, pow_succ (Real.exp _),
      ← show L - k = (L - (k + 1)) + 1 by omega, mul_assoc _ (↑(L.choose k) : ℝ), ← hb]
    ring

lemma flux_sum (L : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (L + 1), arriving L x k * f k =
      ∑ k ∈ Finset.range (L + 1), flux L x k * f (k + 1) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp [arriving, flux]

lemma weighted_forward (q : X → X → ℕ) (p : X → ℝ) (L : ℕ) (x : ℝ) (z : X) :
    forward q (propagateBranch q p L x) z =
      ∑ k ∈ Finset.range (L + 1), bernstein L k x * forward q (layers q p L k) z := by
  unfold forward incoming propagateBranch
  simp only [Finset.sum_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- `thm:branch` The branch polynomial solves the forward equation. -/
theorem branch_forward (hq : Falling q) (hp : Within q L p) (z : X) (t : ℝ) :
    HasDerivAt (fun s : ℝ => propagateBranch q p L (Real.exp (-s)) z)
      (forward q (propagateBranch q p L (Real.exp (-t))) z) t := by
  refine (HasDerivAt.fun_sum (u := Finset.range (L + 1)) (fun k hk =>
    (bernstein_flux L k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) t).mul_const
      (layers q p L k z))).congr_deriv ?_
  rw [weighted_forward]
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [flux_sum _ _ (fun k => layers q p L k z), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [layer_forward hq hp _ (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), flux]
  ring

/-- `thm:branch` The forward equation determines the branch polynomial. -/
theorem branch_unique (hq : Falling q) (hp : Within q L p)
    (f : ℝ → X → ℝ) (h₀ : f 0 = p) (hc : ContinuousOn f (Set.Ici 0))
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (forward q (f t)) (Set.Ici t) t)
    (t : ℝ) (ht : 0 ≤ t) :
    f t = propagateBranch q p L (Real.exp (-t)) := by
  let g : ℝ → X → ℝ := fun s => propagateBranch q p L (Real.exp (-s))
  have hg (s : ℝ) : HasDerivAt g (forward q (g s)) s :=
    hasDerivAt_pi.mpr fun z => branch_forward hq hp z s
  let A : (X → ℝ) →ₗ[ℝ] X → ℝ := {
    toFun := forward q
    map_add' := by
      intro u v
      funext z
      simp only [Pi.add_apply, forward, incoming, add_mul, Finset.sum_add_distrib]
      ring
    map_smul' := by
      intro r u
      funext z
      simp [forward, incoming, mul_sub, Finset.mul_sum, mul_assoc] }
  have he : dist (f 0) (g 0) ≤ 0 := by
    simp only [g, neg_zero, Real.exp_zero, (branch_endpoints q p L).1, h₀, dist_self, le_rfl]
  have h := dist_le_of_trajectories_ODE (v := fun _ => forward q) (a := 0) (b := t)
    (fun _ => (LinearMap.toContinuousLinearMap A).lipschitzWith)
    (hc.mono Set.Icc_subset_Ici_self) (fun s hs => hf s hs.1)
    (fun s _ => (hg s).continuousAt.continuousWithinAt)
    (fun s _ => (hg s).hasDerivWithinAt) he t ⟨ht, le_rfl⟩
  rw [zero_mul] at h
  exact eq_of_dist_eq_zero (le_antisymm h dist_nonneg)

end RareDiscordance
