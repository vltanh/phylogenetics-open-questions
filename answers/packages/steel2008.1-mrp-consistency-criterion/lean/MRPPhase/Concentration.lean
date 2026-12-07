module

public import MRPPhase.TreeExistence

@[expose] public section

namespace MRPPhase

open Filter Finset
open scoped BigOperators Topology

private theorem source_nonneg {m : ℕ} (s : ErrorSchedule m) (truth : Candidate m)
    (i : ℕ) (a : MRPPhase.Tree (s.sites i)) : 0 ≤ sourceProbability s truth i a :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

theorem source_probability_sum {m : ℕ} (s : ErrorSchedule m) (truth : Candidate m)
    (i : ℕ) :
    ∑ a, sourceProbability s truth i a = 1 := by
  let _ := tree_nonempty (s.sites i)
  have hw : 0 < ∑ a : MRPPhase.Tree (s.sites i), weight s truth i a :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  rw [show (∑ a, sourceProbability s truth i a) =
    (∑ a, weight s truth i a / (∑ b, weight s truth i b)) from rfl,
    ← Finset.sum_div, div_self hw.ne']

private theorem profile_nonneg {m n : ℕ} (s : ErrorSchedule m) (truth : Candidate m)
    (inputs : Samples s n) : 0 ≤ profileMass s truth inputs :=
  Finset.prod_nonneg fun _ _ => source_nonneg _ _ _ _

theorem profile_probability_sum {m n : ℕ} (s : ErrorSchedule m) (truth : Candidate m) :
    ∑ inputs : Samples s n, profileMass s truth inputs = 1 := by
  unfold profileMass
  rw [← Fintype.prod_sum]
  simp [source_probability_sum s truth _]

private theorem finite_product_moment {J : Type} [Fintype J] [DecidableEq J]
    {A : J → Type} [∀ j, Fintype (A j)] (p g : ∀ j, A j → ℝ)
    (hp : ∀ j, ∑ a, p j a = 1) (t : Finset J) :
    (∑ x : ∀ j, A j, (∏ j, p j (x j)) * ∏ j ∈ t, g j (x j)) =
      ∏ j ∈ t, ∑ a, p j a * g j a := by
  classical
  let f (j : J) (a : A j) := p j a * if j ∈ t then g j a else 1
  have hmul (x : ∀ j, A j) :
      (∏ j, p j (x j)) * (∏ j ∈ t, g j (x j)) = ∏ j, f j (x j) := by
    rw [show (∏ j ∈ t, g j (x j)) = ∏ j : J, if j ∈ t then g j (x j) else 1 by
      simp]
    rw [← Finset.prod_mul_distrib]
  simp_rw [hmul]
  rw [← Fintype.prod_sum]
  have hs (j : J) : (∑ a, f j a) = if j ∈ t then ∑ a, p j a * g j a else 1 := by
    by_cases hj : j ∈ t <;> simp [f, hj, hp j]
  simp [hs]

theorem profile_centered_second {m n : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m) :
    (∑ u : Samples s n, profileMass s truth u *
      (profileGap s truth rival u - cumMean s truth rival n)^2) = cumVar s truth rival n := by
  classical
  let p (i : Fin n) (u : MRPPhase.Tree (s.sites i)) := sourceProbability s truth i u
  let x (i : Fin n) (u : MRPPhase.Tree (s.sites i)) :=
    contrast s truth rival i u - mean s truth rival i
  let v (i : Fin n) := ∑ u, p i u * (x i u)^2
  have hp (i : Fin n) : ∑ u, p i u = 1 := source_probability_sum s truth i
  have hx (i : Fin n) : ∑ u, p i u * x i u = 0 := by
    simp only [x, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
    exact sub_self _
  have hcenter (u : Samples s n) :
      profileGap s truth rival u - cumMean s truth rival n = ∑ i, x i (u i) := by
    rw [cumMean, ← Fin.sum_univ_eq_sum_range]
    simp [profileGap, x, Finset.sum_sub_distrib]
  have htotal (i j : Fin n) :
      (∑ u : Samples s n, profileMass s truth u * (x i (u i) * x j (u j))) =
        if i = j then v i else 0 := by
    by_cases h : i = j
    · subst j
      have he := finite_product_moment p (fun i u => (x i u)^2) hp {i}
      simpa [profileMass, v, pow_two] using he
    · have he := finite_product_moment p x hp {i,j}
      simpa [profileMass, Finset.prod_pair h, hx, h] using he
  simp_rw [hcenter]
  have hsq (u : Samples s n) :
      (∑ i : Fin n, x i (u i))^2 = ∑ i : Fin n, ∑ j : Fin n, x i (u i) * x j (u j) := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [hsq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (i : Fin n) :
      (∑ u : Samples s n, ∑ j : Fin n, profileMass s truth u * (x i (u i)*x j (u j))) =
        ∑ j : Fin n, ∑ u : Samples s n, profileMass s truth u * (x i (u i)*x j (u j)) :=
    Finset.sum_comm
  simp only [he, htotal, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Fin.sum_univ_eq_sum_range (fun i =>
    ∑ u, sourceProbability s truth i u * (contrast s truth rival i u - mean s truth rival i)^2) n

theorem pair_loss_probability_bound {m n : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m)
    (hp : 0 < cumMean s truth rival n) :
    1 - pairWin s truth rival n ≤ cumVar s truth rival n / (cumMean s truth rival n)^2 := by
  classical
  let μ := cumMean s truth rival n
  have hsum := profile_probability_sum (n := n) s truth
  rw [← hsum, pairWin, ← Finset.sum_sub_distrib, ← profile_centered_second s truth rival,
    Finset.sum_div]
  apply Finset.sum_le_sum
  intro u _
  have hm := profile_nonneg s truth u
  have hs : 0 < μ^2 := pow_pos hp _
  change profileMass s truth u - (if 0 < profileGap s truth rival u then _ else 0) ≤ _
  split_ifs with h
  · rw [sub_self]
    exact div_nonneg (mul_nonneg hm (sq_nonneg _)) hs.le
  · rw [sub_zero]
    apply (le_div_iff₀ hs).mpr
    apply mul_le_mul_of_nonneg_left _ hm
    have hg : profileGap s truth rival u ≤ 0 := le_of_not_gt h
    change μ^2 ≤ (profileGap s truth rival u - μ)^2
    have hh : μ ≤ μ - profileGap s truth rival u := by linarith
    nlinarith [pow_le_pow_left₀ hp.le hh 2]

theorem opt_probability_union_bound {m n : ℕ} (s : ErrorSchedule m) (truth : Candidate m) :
    1 - optProbability s truth true n ≤
      ∑ rival ∈ Finset.univ.erase truth, (1 - pairWin s truth rival n) := by
  classical
  let rivals := Finset.univ.erase truth
  have hsum := profile_probability_sum (n := n) s truth
  have he (u : Samples s n) : (∀ r : Candidate m, r ≠ truth → 0 < profileGap s truth r u) ↔
      ∀ r ∈ rivals, 0 < profileGap s truth r u := by simp [rivals]
  have hopt : 1 - optProbability s truth true n =
      ∑ u : Samples s n, (profileMass s truth u -
        if ∀ r ∈ rivals, 0 < profileGap s truth r u then profileMass s truth u else 0) := by
    rw [← hsum, optProbability, ← Finset.sum_sub_distrib]
    simp only [ite_true, he]
  have hpair (r : Candidate m) : 1 - pairWin s truth r n =
      ∑ u : Samples s n, (profileMass s truth u -
        if 0 < profileGap s truth r u then profileMass s truth u else 0) := by
    rw [← hsum, pairWin, ← Finset.sum_sub_distrib]
  rw [hopt]
  simp only [hpair]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  by_cases h : ∀ r ∈ rivals, 0 < profileGap s truth r u
  · rw [ite_eq_left h, sub_self]
    apply Finset.sum_nonneg
    intro r hr
    rw [ite_eq_left (h r hr), sub_self]
  · have hm := profile_nonneg s truth u
    push Not at h
    obtain ⟨r, hr, hgap⟩ := h
    have hrbad : ¬ ∀ r ∈ rivals, 0 < profileGap s truth r u :=
      fun hh => (not_lt.mpr hgap) (hh r hr)
    rw [ite_eq_right hrbad, sub_zero]
    exact (show profileMass s truth u ≤ ∑ r ∈ rivals,
      (profileMass s truth u - if 0 < profileGap s truth r u then profileMass s truth u else 0) from
      (by rw [ite_eq_right (not_lt.mpr hgap), sub_zero] :
        profileMass s truth u ≤ profileMass s truth u -
          if 0 < profileGap s truth r u then profileMass s truth u else 0).trans
        (Finset.single_le_sum
          (f := fun r => profileMass s truth u -
            if 0 < profileGap s truth r u then profileMass s truth u else 0)
          (fun r _ => by split_ifs <;> linarith) hr))

private theorem finite_event_at_most_one {m n : ℕ} (s : ErrorSchedule m) (truth : Candidate m)
    (event : Samples s n → Prop)
    [DecidablePred event] :
    (∑ u : Samples s n, if event u then profileMass s truth u else 0) ≤ 1 := by
  rw [← profile_probability_sum (n := n) s truth]
  exact Finset.sum_le_sum (fun u _ => by split_ifs <;> simp [profile_nonneg s truth u])

private theorem cum_variance_nonneg {m : ℕ} (s : ErrorSchedule m) (truth rival : Candidate m)
    (n : ℕ) : 0 ≤ cumVar s truth rival n :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (source_nonneg _ _ _ _) (sq_nonneg _)

theorem moment_condition_sufficient {m : ℕ} (s : ErrorSchedule m) (truth : Candidate m)
    (hmean : ∀ rival : Candidate m, rival ≠ truth →
      Tendsto (fun n => cumMean s truth rival n /
        (1 + Real.sqrt (cumVar s truth rival n))) atTop atTop) :
    consistent s truth := by
  classical
  have hpair (r : Candidate m) (hr : r ≠ truth) :
      Tendsto (fun n => 1 - pairWin s truth r n) atTop (𝓝 0) := by
    let z (n : ℕ) := cumMean s truth r n / (1 + Real.sqrt (cumVar s truth r n))
    have hz : Tendsto z atTop atTop := hmean r hr
    have hinv : Tendsto (fun n => (z n)⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hz).pow 2
    apply tendsto_const_nhds.squeeze' hinv
    · apply Eventually.of_forall
      intro n
      exact sub_nonneg.mpr (finite_event_at_most_one s truth (fun u => 0 < profileGap s truth r u))
    · filter_upwards [hz.eventually_gt_atTop 0] with n hp
      have hV := cum_variance_nonneg s truth r n
      have hden : 0 < 1 + Real.sqrt (cumVar s truth r n) :=
        add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _)
      have hd : 0 < cumMean s truth r n := (div_pos_iff_of_pos_right hden).mp hp
      have hupper : cumVar s truth r n ≤ (1 + Real.sqrt (cumVar s truth r n))^2 := by
        nlinarith [Real.sq_sqrt hV, Real.sqrt_nonneg (cumVar s truth r n)]
      calc
        _ ≤ cumVar s truth r n / (cumMean s truth r n)^2 :=
          pair_loss_probability_bound s truth r hd
        _ ≤ (1 + Real.sqrt (cumVar s truth r n))^2 / (cumMean s truth r n)^2 :=
          div_le_div_of_nonneg_right hupper (sq_nonneg _)
        _ = (z n)⁻¹ ^ 2 := by dsimp [z]; rw [inv_div, div_pow]
  have hsum : Tendsto (fun n => ∑ r ∈ Finset.univ.erase truth, (1-pairWin s truth r n))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ.erase truth) (fun r hr => hpair r (mem_erase.mp hr).1)
  have ht : Tendsto (fun n => 1 - optProbability s truth true n) atTop (𝓝 0) :=
    tendsto_const_nhds.squeeze' hsum
      (Eventually.of_forall fun n => sub_nonneg.mpr (by
        unfold optProbability
        apply finite_event_at_most_one s truth))
      (Eventually.of_forall fun n => opt_probability_union_bound s truth)
  simpa [consistent] using ht.const_sub (1 : ℝ)

end MRPPhase
