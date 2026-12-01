module

public import BalancedDeletion.Balance

@[expose] public section
namespace BalancedDeletion

variable {n : ℕ}

theorem homogeneous_zero (f : ℝ → ℝ) (a : ℝ) (h0 : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (-a * f t) t) : ∀ t, f t = 0 := by
  let g : ℝ → ℝ := fun t => Real.exp (a * t) * f t
  have hg : ∀ t, HasDerivAt g 0 t := by
    intro t
    have hex : HasDerivAt (fun u : ℝ => Real.exp (a * u))
        (Real.exp (a * t) * a) t := (hasDerivAt_const_mul a).exp
    convert hex.mul (hd t) using 1 <;> dsimp [g] <;> ring
  intro t
  have hc := is_const_of_deriv_eq_zero
    (fun u => (hg u).differentiableAt) (fun u => (hg u).deriv) t 0
  have hp : Real.exp (a * t) * f t = 0 := by simpa [g, h0] using hc
  exact (mul_eq_zero.mp hp).resolve_left (Real.exp_ne_zero _)

/-- Uniqueness uses the actual triangular generator and no assumed probabilistic law. -/
theorem forward_unique (w : Rates n) (p q : ℝ → State n → ℝ)
    (hp : IsForwardSolution w p) (hq : IsForwardSolution w q) : p = q := by
  have aux : ∀ d : ℕ, ∀ S : State n, n - S.card = d → ∀ t, p t S = q t S := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro S hS
        have hinter : ∀ i ∈ Sᶜ, ∀ t, p t (insert i S) = q t (insert i S) := by
          intro i hi t
          have hlt := deficit_insert_lt S i (Finset.mem_compl.mp hi)
          exact ih (n - (insert i S).card) (by omega) (insert i S) rfl t
        have hd : ∀ t, HasDerivAt (fun u => p u S - q u S)
            (-outgoing w S * (p t S - q t S)) t := by
          intro t
          have hs : (∑ i ∈ Sᶜ, w (insert i S) i * p t (insert i S)) =
              ∑ i ∈ Sᶜ, w (insert i S) i * q t (insert i S) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hinter i hi t]
          convert (hp.2 S t).sub (hq.2 S t) using 1
          unfold forward
          rw [hs]
          ring
        have hz : p 0 S - q 0 S = 0 := by rw [hp.1 S, hq.1 S]; ring
        intro t
        exact sub_eq_zero.mp (homogeneous_zero _ (outgoing w S) hz hd t)
  funext t S
  exact aux (n - S.card) S rfl t

theorem iid_initial (S : State n) :
    iidLaw n 0 S = if S = Finset.univ then 1 else 0 := by
  by_cases hs : S = Finset.univ
  · simp [iidLaw, noEvent, profile, localFactor, hs]
  · have hr : n - S.card ≠ 0 := by
      intro hz
      exact hs ((deficit_zero_iff S).mp hz)
    simp [iidLaw, noEvent, profile, localFactor, hs, zero_pow hr]

theorem iid_derivative (S : State n) (t : ℝ) :
    HasDerivAt (fun u => iidLaw n u S)
      (noEvent n t *
        (((n - S.card : ℕ) : ℝ) * (localFactor t) ^ (n - S.card - 1) -
         (S.card : ℝ) * (localFactor t) ^ (n - S.card))) t := by
  have he : HasDerivAt (fun u : ℝ => noEvent n u)
      (noEvent n t * -(n : ℝ)) t := by
    simpa [noEvent] using
      (show HasDerivAt (fun u : ℝ => -(n : ℝ) * u) (-(n : ℝ)) t from
        hasDerivAt_const_mul (-(n : ℝ))).exp
  have hl : HasDerivAt localFactor (Real.exp t) t :=
    (Real.hasDerivAt_exp t).sub_const 1
  have hp : HasDerivAt (fun u => iidLaw n u S)
      ((noEvent n t * -(n : ℝ)) * (localFactor t) ^ (n - S.card) +
       noEvent n t * (((n - S.card : ℕ) : ℝ) *
         (localFactor t) ^ (n - S.card - 1) * Real.exp t)) t := by
    simpa only [iidLaw, profile] using he.mul (hl.pow (n - S.card))
  have hc : (n : ℝ) = (S.card : ℝ) + ((n - S.card : ℕ) : ℝ) := by
    have hh : S.card + (n - S.card) = n := Nat.add_sub_of_le (card_le S)
    exact_mod_cast hh.symm
  by_cases hz : n - S.card = 0
  · have hc' : (n : ℝ) = (S.card : ℝ) := by simpa [hz] using hc
    simpa only [hz, pow_zero, Nat.cast_zero, zero_mul, mul_zero, sub_zero, zero_sub,
      mul_one, add_zero, hc', mul_neg] using hp
  · have hpow : (localFactor t) ^ (n - S.card) =
        (localFactor t) ^ (n - S.card - 1) * localFactor t := by
      have hNat : n - S.card = (n - S.card - 1) + 1 := by omega
      conv_lhs => rw [hNat, pow_succ]
    convert hp using 1
    rw [hc, hpow]
    unfold localFactor
    ring

theorem iid_forward_of_balanced (w : Rates n) (hb : Balanced w) :
    IsForwardSolution w (iidLaw n) := by
  constructor
  · exact iid_initial
  · intro S t
    have hf : forward w (iidLaw n t) S =
        noEvent n t *
          (((n - S.card : ℕ) : ℝ) * (localFactor t) ^ (n - S.card - 1) -
           (S.card : ℝ) * (localFactor t) ^ (n - S.card)) := by
      unfold iidLaw
      rw [forward_scale, forward_profile, (hb S).1, (hb S).2]
    rw [hf]
    exact iid_derivative S t

theorem balanced_of_iid_forward (w : Rates n)
    (hw : IsForwardSolution w (iidLaw n)) : Balanced w := by
  apply (balanced_iff_two_probes w).mpr
  have hu := iid_forward_of_balanced (unitRates n) unit_balanced
  have heq : ∀ S t, forward w (iidLaw n t) S =
      forward (unitRates n) (iidLaw n t) S := by
    intro S t
    exact (hw.2 S t).unique (hu.2 S t)
  have hprobe : ∀ S (c : ℝ), 0 < c + 1 →
      forward w (profile n c) S = forward (unitRates n) (profile n c) S := by
    intro S c hc
    have h := heq S (Real.log (c + 1))
    have hl : localFactor (Real.log (c + 1)) = c := by
      rw [localFactor, Real.exp_log hc]
      ring
    change forward w (fun T => noEvent n (Real.log (c + 1)) *
        profile n (localFactor (Real.log (c + 1))) T) S =
      forward (unitRates n) (fun T => noEvent n (Real.log (c + 1)) *
        profile n (localFactor (Real.log (c + 1))) T) S at h
    rw [hl, forward_scale, forward_scale] at h
    exact mul_left_cancel₀ (Real.exp_ne_zero _) h
  intro S
  exact ⟨hprobe S 1 (by norm_num), hprobe S 2 (by norm_num)⟩

/-- Complete iff characterization within the specified finite deletion family. -/
theorem iid_forward_iff_balanced (w : Rates n) :
    IsForwardSolution w (iidLaw n) ↔ Balanced w :=
  ⟨balanced_of_iid_forward w, iid_forward_of_balanced w⟩

theorem endpoint_law_iff_balanced (w : Rates n) (p : ℝ → State n → ℝ)
    (hp : IsForwardSolution w p) : p = iidLaw n ↔ Balanced w := by
  constructor
  · intro h
    rw [h] at hp
    exact balanced_of_iid_forward w hp
  · intro h
    exact forward_unique w p (iidLaw n) hp (iid_forward_of_balanced w h)

theorem iid_nonnegative (t : ℝ) (ht : 0 ≤ t) (S : State n) :
    0 ≤ iidLaw n t S := by
  have he : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr ht
  unfold iidLaw noEvent profile localFactor
  exact mul_nonneg (le_of_lt (Real.exp_pos _)) (pow_nonneg (by linarith) _)

theorem sum_profiles (c : ℝ) : (∑ S : State n, profile n c S) = (1 + c) ^ n := by
  have h := Fintype.prod_add (fun _ : Fin n => (1 : ℝ)) (fun _ => c)
  simpa [profile, Finset.card_compl] using h.symm

theorem iid_normalized (t : ℝ) : (∑ S : State n, iidLaw n t S) = 1 := by
  unfold iidLaw
  rw [← Finset.mul_sum, sum_profiles]
  have hc : 1 + localFactor t = Real.exp t := by unfold localFactor; ring
  rw [hc, ← Real.exp_natCast_mul]
  unfold noEvent
  rw [← Real.exp_add]
  have he : -(n : ℝ) * t + (n : ℝ) * t = 0 := by ring
  rw [he, Real.exp_zero]

/-- The local factors are exactly the factors in Ezawa's isolated-history formula. -/
theorem ezawa_factorization (t : ℝ) (S : State n) :
    iidLaw n t S = noEvent n t * ∏ i ∈ Sᶜ, localFactor t := by
  simp [iidLaw, profile, Finset.card_compl]

theorem one_deletion_ratio (t : ℝ) (i : Fin n) :
    iidLaw n t (Finset.univ.erase i) / noEvent n t = localFactor t := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  have hcard : (Finset.univ.erase i : State n).card = n - 1 := by simp
  have hd : n - (n - 1) = 1 := by omega
  rw [iidLaw, profile, hcard, hd, pow_one]
  exact mul_div_cancel_left₀ _ (Real.exp_ne_zero _)

theorem factorization_from_isolated_histories (t : ℝ) (S : State n) :
    iidLaw n t S = noEvent n t *
      ∏ i ∈ Sᶜ, (iidLaw n t (Finset.univ.erase i) / noEvent n t) := by
  simp_rw [one_deletion_ratio]
  exact ezawa_factorization t S

end BalancedDeletion
