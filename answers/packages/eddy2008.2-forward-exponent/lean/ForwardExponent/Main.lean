import ForwardExponent.Defs

set_option autoImplicit false

namespace ForwardExponent

open scoped BigOperators

theorem tilted_second_moment :
    ((rho * biasedOdds true)^2 + (rho * biasedOdds false)^2) / 2 = 1 := by
  norm_num [rho, biasedOdds]

theorem tilted_positive_drift :
    (49 / 50 : ℝ) * Real.log (7 / 5) + (1 / 50 : ℝ) * Real.log (1 / 5) > 0 := by
  have hg : 0 < Real.log (7 / 5 : ℝ) := Real.log_pos (by norm_num)
  have h : Real.log (5 : ℝ) < Real.log ((7 / 5 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  have hl : Real.log (1 / 5 : ℝ) = -Real.log (5 : ℝ) := by
    rw [one_div, Real.log_inv]
  rw [hl]
  norm_num at h ⊢
  linarith

theorem square_tilt_is_probability :
    (∑ a : Bool, squareTilt a) = 1 := by
  norm_num [Fintype.sum_bool, squareTilt, nullLetter, rho, biasedOdds]

theorem square_tilt_product {L : ℕ} (f : (Fin L → Bool) → ℝ) :
    nullExpectation squareTilt f =
      nullExpectation nullLetter
        (fun x => (∏ i : Fin L, rho * biasedOdds (x i))^2 * f x) := by
  unfold nullExpectation
  apply Finset.sum_congr rfl
  intro x _
  simp [squareTilt, Finset.prod_mul_distrib, Finset.prod_pow, mul_assoc]

private theorem nullExpectation_mono {A : Type} [Fintype A] {L : ℕ}
    (r : A → ℝ) (hr : ∀ a, 0 ≤ r a)
    (f g : (Fin L → A) → ℝ) (hle : ∀ x, f x ≤ g x) :
    nullExpectation r f ≤ nullExpectation r g := by
  unfold nullExpectation
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (hle x) (Finset.prod_nonneg fun i _ => hr (x i))

private theorem nullExpectation_div {A : Type} [Fintype A] {L : ℕ}
    (r : A → ℝ) (D : (Fin L → A) → ℝ) (c : ℝ) :
    nullExpectation r (fun x => D x / c) = nullExpectation r D / c := by
  simp only [nullExpectation, ← mul_div_assoc, Finset.sum_div]

theorem likelihood_ratio_tail_upper {A : Type} [Fintype A] {L : ℕ}
    (r : A → ℝ) (D : (Fin L → A) → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hD : ∀ x, 0 ≤ D x) (s : ℝ) :
    nullExpectation r (thresholdEvent D s) ≤ nullExpectation r D / Real.exp s := by
  rw [← nullExpectation_div]
  apply nullExpectation_mono _ hr
  intro x
  unfold thresholdEvent
  split_ifs with h
  · rw [le_div_iff₀ (Real.exp_pos s), one_mul]
    exact h
  · exact div_nonneg (hD x) (Real.exp_pos s).le

theorem length_conditioned_tail_upper {A : Type} [Fintype A] {L : ℕ}
    (r : A → ℝ) (D : (Fin L → A) → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hD : ∀ x, 0 ≤ D x) (hb : 0 < nullExpectation r D)
    (s : ℝ) :
    nullExpectation r (thresholdEvent (oddsAt r true D) s) ≤ 1 / Real.exp s := by
  have hp : ∀ x, 0 ≤ oddsAt r true D x := fun x => div_nonneg (hD x) hb.le
  have hmean : nullExpectation r (oddsAt r true D) = 1 := by
    change nullExpectation r (fun x => D x / nullExpectation r D) = 1
    rw [nullExpectation_div, div_self hb.ne']
  rw [← hmean]
  exact likelihood_ratio_tail_upper r _ hr hp s

theorem square_tilt_event_lower {L : ℕ} (event : (Fin L → Bool) → ℝ) (s : ℝ)
    (hevent : ∀ x, 0 ≤ event x)
    (hband : ∀ x, 0 < event x → (∏ i : Fin L, rho * biasedOdds (x i)) ≤ Real.exp s) :
    nullExpectation squareTilt event / Real.exp (2 * s) ≤ nullExpectation nullLetter event := by
  rw [div_le_iff₀ (Real.exp_pos _), square_tilt_product]
  have hscale : nullExpectation nullLetter (fun x => Real.exp (2 * s) * event x) =
      nullExpectation nullLetter event * Real.exp (2 * s) := by
    simp only [nullExpectation, mul_comm (Real.exp (2 * s)), ← mul_assoc, Finset.sum_mul]
  rw [← hscale]
  apply nullExpectation_mono _ (fun _ => by norm_num [nullLetter])
  intro x
  by_cases h : 0 < event x
  · have hnonneg : 0 ≤ ∏ i : Fin L, rho * biasedOdds (x i) := by
      apply Finset.prod_nonneg
      intro i _
      cases x i <;> norm_num [rho, biasedOdds]
    rw [two_mul, Real.exp_add, ← pow_two]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnonneg (hband x h) 2) (hevent x)
  · simp [(le_of_not_gt h).antisymm (hevent x)]

private theorem fit_product_eq {L : ℕ} (x : Fin L → Bool) (I : Interval L)
    (J : Interval 2) (hJ : J.1 ≤ J.2) (_hfit : intervalLength J ≤ intervalLength I) :
    (∏ i ∈ intervalPositions I,
      if J.1.val + (i.val - I.1.val) < 2 + (intervalLength I - intervalLength J)
      then biasedOdds (x i) else 1) =
    ∏ i ∈ intervalPositions I, biasedOdds (x i) := by
  apply Finset.prod_congr rfl
  intro i hi
  have hmem := Finset.mem_Icc.mp hi
  have hleft : I.1.val ≤ i.val := hmem.1
  have hright : i.val ≤ I.2.val := hmem.2
  have hJval : J.1.val ≤ J.2.val := hJ
  have hlast := J.2.isLt
  unfold intervalLength at _hfit ⊢
  have h : J.1.val + (i.val - I.1.val) < 2 +
      (I.2.val + 1 - I.1.val - (J.2.val + 1 - J.1.val)) := by omega
  exact ite_eq_left h

theorem padded_two_specialization {L : ℕ} (x : Fin L → Bool)
    (I : Interval L) (hI : I.1 ≤ I.2) :
    paddedDomainOdds 2 x I = twoDomainOdds x I := by
  classical
  have hlength : 1 ≤ intervalLength I := by
    unfold intervalLength
    have h : I.1.val ≤ I.2.val := hI
    omega
  unfold paddedDomainOdds twoDomainOdds
  have hprod (J : Interval 2) :
      (if J.1 ≤ J.2 ∧ intervalLength J ≤ intervalLength I then
        let k := intervalLength I - intervalLength J
        insertionMass J k * ∏ i ∈ intervalPositions I,
          if J.1.val + (i.val - I.1.val) < 2 + k then biasedOdds (x i) else 1
      else 0) =
      (if J.1 ≤ J.2 ∧ intervalLength J ≤ intervalLength I then
        insertionMass J (intervalLength I - intervalLength J) else 0) *
        ∏ i ∈ intervalPositions I, biasedOdds (x i) := by
    split_ifs with h
    · dsimp only
      rw [fit_product_eq x I J h.1 h.2]
    · simp
  simp_rw [hprod, ← Finset.sum_mul, ← mul_assoc]
  congr 1
  generalize h : intervalLength I = n at hlength ⊢
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [fragmentWeight, intervalLength, insertionMass, hlength]
  obtain _ | _ | _ | k := n
  · omega
  · norm_num [twoLengthMass, insertionMass]
  · norm_num [twoLengthMass, insertionMass]
  · norm_num [twoLengthMass, insertionMass]
    ring

private theorem loop_bounds (L : ℕ) (hL : 0 < L) (q : ℝ) (hq : hitMode q) :
    (0 < flankLoop L q ∧ flankLoop L q < 1) ∧
      (0 < nullLoop L ∧ nullLoop L < 1) := by
  have hcast : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hnull : 0 < nullLoop L ∧ nullLoop L < 1 := by
    unfold nullLoop
    exact ⟨div_pos hcast (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
  refine ⟨?_, hnull⟩
  have hn : 0 ≤ q / (1 - q) := by rcases hq with rfl | rfl <;> norm_num
  unfold flankLoop
  exact ⟨div_pos hcast (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem rawOdds_contains_domain {A : Type} {L : ℕ} (hL : 0 < L) (q : ℝ)
    (hq : hitMode q) (D : (Fin L → A) → Interval L → ℝ) (x : Fin L → A)
    (hD : ∀ J, 0 ≤ D x J) (I : Interval L) (hI : I.1 ≤ I.2) :
    layoutFactor L q * (D x I / (flankLoop L q)^intervalLength I) ≤ rawOdds q D x := by
  let p := flankLoop L q
  have hq0 : 0 ≤ q := by rcases hq with rfl | rfl <;> norm_num
  have hq1 : q < 1 := by rcases hq with rfl | rfl <;> norm_num
  obtain ⟨⟨hp0, hp1⟩, ⟨hr0, hr1⟩⟩ := loop_bounds L hL q hq
  have hfactor : 0 ≤ layoutFactor L q :=
    div_nonneg
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le) (sq_nonneg _)) (pow_nonneg hp0.le _))
      (mul_nonneg (sub_nonneg.mpr hr1.le) (pow_nonneg hr0.le _))
  have hmem : {I} ∈ layouts L := by
    rcases I with ⟨left, right⟩
    simpa [layouts] using hI
  unfold rawOdds
  apply mul_le_mul_of_nonneg_left _ hfactor
  let term (F : Finset (Interval L)) :=
    (q * (1 - p))^(F.card - 1) * ∏ J ∈ F, D x J / p^intervalLength J
  have hterm (F : Finset (Interval L)) : 0 ≤ term F := by
    apply mul_nonneg (pow_nonneg (mul_nonneg hq0 (sub_nonneg.mpr hp1.le)) _)
    exact Finset.prod_nonneg fun J _ => div_nonneg (hD J) (pow_nonneg hp0.le _)
  have hsingle := Finset.single_le_sum (fun F (_ : F ∈ layouts L) => hterm F) hmem
  simpa only [term, Finset.card_singleton, Nat.sub_self, pow_zero, Finset.prod_singleton,
    one_mul] using hsingle

theorem two_length_mass_normalized : HasSum twoLengthMass 1 := by
  rw [← hasSum_nat_add_iff' 3]
  have h := (hasSum_geometric_of_lt_one (r := rho) (by norm_num [rho])
    (by norm_num [rho])).div_const 30
  convert h using 1 <;> norm_num [twoLengthMass, rho, Finset.sum_range_succ]

private theorem rpow_below_square_chord (x β : ℝ) (hx : 0 < x) (hne : x ≠ 1)
    (hβ : 0 < β) (hβ2 : β < 2) :
    x ^ β < (1 - β / 2) + (β / 2) * x^2 := by
  have hN : (0 : ℝ) ≠ Real.log x * 2 :=
    (mul_ne_zero (Real.log_ne_zero_of_pos_of_ne_one hx hne) (by norm_num)).symm
  have h := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log x * 2)) hN
    (show 0 < 1 - β / 2 by linarith) (show 0 < β / 2 by positivity)
    (show 1 - β / 2 + β / 2 = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [show β / 2 * (Real.log x * 2) = Real.log x * β by ring,
    Real.exp_mul, Real.exp_log hx, Real.exp_mul, Real.exp_log hx, Real.rpow_two] at h
  exact h

theorem tilted_subcritical_moment (β : ℝ) (hβ : 0 < β) (hβ2 : β < 2) :
    ((rho * biasedOdds true)^β + (rho * biasedOdds false)^β) / 2 < 1 := by
  have h₁ := rpow_below_square_chord (rho * biasedOdds true) β
    (by norm_num [rho, biasedOdds]) (by norm_num [rho, biasedOdds]) hβ hβ2
  have h₂ := rpow_below_square_chord (rho * biasedOdds false) β
    (by norm_num [rho, biasedOdds]) (by norm_num [rho, biasedOdds]) hβ hβ2
  norm_num [rho, biasedOdds] at h₁ h₂ ⊢
  linarith

theorem power_likelihood_ratio_tail_upper {A : Type} [Fintype A] {L : ℕ}
    (r : A → ℝ) (D : (Fin L → A) → ℝ)
    (hr : ∀ a, 0 ≤ r a) (hD : ∀ x, 0 ≤ D x) (s β : ℝ) (hβ : 0 ≤ β) :
    nullExpectation r (thresholdEvent D s) ≤
      nullExpectation r (fun x => (D x)^β) / Real.exp (β * s) := by
  rw [← nullExpectation_div]
  apply nullExpectation_mono _ hr
  intro x
  unfold thresholdEvent
  split_ifs with h
  · rw [le_div_iff₀ (Real.exp_pos _), one_mul, mul_comm β s, Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos s).le h hβ
  · exact div_nonneg (Real.rpow_nonneg (hD x) _) (Real.exp_pos _).le

end ForwardExponent
