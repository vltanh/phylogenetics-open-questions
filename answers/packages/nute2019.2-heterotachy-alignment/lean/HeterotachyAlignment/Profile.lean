module
public import HeterotachyAlignment.ProfileDefs

@[expose] public noncomputable section
namespace HeterotachyAlignment

theorem profile_rates (s : ℝ) (hs : 0 ≤ s) :
    0 < profileA s ∧ profileA s ≤ 1 ∧ 0 < profileB s := by
  rcases hs.eq_or_lt with eq | pos
  · subst s
    norm_num [profileA, profileB]
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr pos)
  have hn := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos pos))
  simp only [profileA, profileB, ite_eq_right pos.ne']
  exact ⟨div_pos pos he, (div_le_one he).mpr (by linarith [Real.add_one_le_exp s]),
    div_pos pos (mul_pos (by norm_num) hn)⟩

private lemma rate_ratio (s : ℝ) : profileB s = Real.exp s * profileA s / 19 := by
  by_cases eq : s = 0
  · subst s
    norm_num [profileA, profileB]
  have he := Real.exp_pos s
  have hn : Real.exp s - 1 ≠ 0 := sub_ne_zero.mpr (mt (Real.exp_eq_one_iff _).mp eq)
  have hn' : 1 - Real.exp (-s) = (Real.exp s - 1) / Real.exp s := by
    rw [Real.exp_neg]
    field_simp
  simp only [profileA, profileB, ite_eq_right eq, hn']
  field_simp

theorem profile_zero_limit :
    Filter.Tendsto profileA (nhdsWithin 0 {0}ᶜ) (nhds 1) ∧
      Filter.Tendsto profileB (nhdsWithin 0 {0}ᶜ) (nhds (1 / 19)) := by
  have slope := (Real.hasDerivAt_exp 0).tendsto_slope_zero
  simp only [zero_add, Real.exp_zero, smul_eq_mul] at slope
  have ha : Filter.Tendsto profileA (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
    have inv := slope.inv₀ one_ne_zero
    rw [inv_one] at inv
    apply inv.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have ne : s ≠ 0 := hs
    simp [profileA, ne, div_eq_mul_inv, mul_comm]
  refine ⟨ha, ?_⟩
  have h := (Real.continuous_exp.continuousWithinAt.tendsto.mul ha).div_const 19
  rw [Real.exp_zero, one_mul] at h
  exact h.congr' (Filter.Eventually.of_forall fun s => (rate_ratio s).symm)

theorem profile_frequency (s : ℝ) (hs : 0 ≤ s) :
    profileH s = Real.exp s / (19 + Real.exp s) := by
  have ha := (profile_rates s hs).1
  have he := Real.exp_pos s
  unfold profileH
  rw [rate_ratio]
  field_simp

theorem profile_balance (s : ℝ) (hs : 0 ≤ s) :
    profileH s * profileA s = (1 - profileH s) * profileB s := by
  obtain ⟨ha, _, hb⟩ := profile_rates s hs
  unfold profileH
  field_simp
  ring

theorem profile_decay (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ Real.exp (-(1 + profileB s) * t) ∧
    Real.exp (-(1 + profileB s) * t) ≤ Real.exp (-(profileA s + profileB s) * t) ∧
    Real.exp (-(profileA s + profileB s) * t) ≤ 1 := by
  obtain ⟨ha, hle, hb⟩ := profile_rates s hs
  exact ⟨(Real.exp_pos _).le, Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (add_le_add_left hle _)) ht),
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (add_pos ha hb).le) ht)⟩

theorem profile_row_formula (h e f : ℝ) (fav i j : Fin 20) :
    profileRow h e f fav i j =
      if j = fav then profileFav h e fav i else
      (1 - profileFav h e fav i) / 19 +
        (if i = fav then 0 else f) * ((if j = i then 1 else 0) - 1 / 19) := by
  by_cases hj : j = fav
  · simp [profileRow, hj]
  by_cases hi : i = fav
  · simp [profileRow, hi, hj, Ne.symm hj]
  · simp only [profileRow, ite_eq_right hj, ite_eq_right hi, eq_comm (a := j) (b := i)]
    ring

theorem profile_row_sum (h e f : ℝ) (fav i : Fin 20) :
    ∑ j, profileRow h e f fav i j = 1 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ fav)]
  have ordinary : (∑ j ∈ Finset.univ.erase fav, profileRow h e f fav i j) =
      ∑ j ∈ Finset.univ.erase fav, ((1 - profileFav h e fav i) / 19 +
        ((if i = j then 1 else 0) - (1 - (if i = fav then 1 else 0)) / 19) * f) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact ite_eq_right (Finset.mem_erase.mp hj).1
  rw [ordinary]
  norm_num [profileRow, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.card_erase_of_mem]
  by_cases hi : i = fav <;> simp [hi] <;> ring

theorem profile_row_nonneg (h e f : ℝ) (fav i j : Fin 20)
    (hh : 0 ≤ h) (h1 : h ≤ 1) (hf : 0 ≤ f) (hfe : f ≤ e) (he : e ≤ 1) :
    0 ≤ profileRow h e f fav i j := by
  have hp := mul_nonneg hh (sub_nonneg.mpr he)
  have hq := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr he)
  rw [profile_row_formula]
  unfold profileFav
  split_ifs <;> linarith

theorem profile_stochastic (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (fav i : Fin 20) :
    (∀ j, 0 ≤ profileTransition s t fav i j) ∧ ∑ j, profileTransition s t fav i j = 1 := by
  obtain ⟨hf, hfe, he⟩ := profile_decay s t hs ht
  have hp := Real.exp_pos s
  refine ⟨fun j => profile_row_nonneg _ _ _ _ _ _ ?_ ?_ hf hfe he, profile_row_sum _ _ _ _ _⟩
  · rw [profile_frequency s hs]
    positivity
  · rw [profile_frequency s hs]
    exact (div_le_one (by positivity)).mpr (by linarith)

private lemma favorite_mass (q : Fin 20 → ℝ) (unit : ∑ j, q j = 1) (h e : ℝ) (fav : Fin 20) :
    ∑ j, q j * profileFav h e fav j = h + (q fav - h) * e := by
  have expand (j : Fin 20) : q j * profileFav h e fav j =
      q j * h + ((if j = fav then q j else 0) - q j * h) * e := by
    unfold profileFav
    split <;> ring
  simp only [expand, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    unit, one_mul, Fintype.sum_ite_eq']

private lemma ordinary_mass (q : Fin 20 → ℝ) (unit : ∑ j, q j = 1)
    (h e f : ℝ) (fav k : Fin 20) (hk : k ≠ fav) :
    ∑ j, q j * profileRow h e f fav j k =
      (1 - (h + (q fav - h) * e)) / 19 + (q k - (1 - q fav) / 19) * f := by
  have expand (j : Fin 20) : q j * profileRow h e f fav j k =
      (q j - q j * profileFav h e fav j) / 19 +
       ((if j = k then q j else 0) - (q j - (if j = fav then q j else 0)) / 19) * f := by
    unfold profileRow
    rw [ite_eq_right hk]
    split_ifs <;> ring
  simp only [expand, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
    Finset.sum_sub_distrib, unit, favorite_mass q unit, Fintype.sum_ite_eq']

theorem profile_row_composition (h e f r u : ℝ) (fav i k : Fin 20) :
    (∑ j, profileRow h e f fav i j * profileRow h r u fav j k) =
      profileRow h (e * r) (f * u) fav i k := by
  have unit := profile_row_sum h e f fav i
  by_cases hk : k = fav
  · subst k
    have hf (l m : ℝ) (j : Fin 20) : profileRow h l m fav j fav = profileFav h l fav j :=
      ite_eq_left rfl
    simp only [hf, favorite_mass _ unit]
    unfold profileFav
    ring
  · rw [ordinary_mass _ unit _ _ _ _ _ hk]
    simp only [profileRow, ite_eq_right hk, ite_true, profileFav]
    ring

theorem profile_semigroup (s t u : ℝ) (fav i k : Fin 20) :
    (∑ j, profileTransition s t fav i j * profileTransition s u fav j k) =
      profileTransition s (t + u) fav i k := by
  unfold profileTransition
  rw [profile_row_composition, mul_add, mul_add, Real.exp_add, Real.exp_add]

theorem profile_identity (s : ℝ) (fav i j : Fin 20) :
    profileTransition s 0 fav i j = if i = j then 1 else 0 := by
  simp only [profileTransition, profileRow, profileFav, mul_zero, Real.exp_zero, mul_one]
  by_cases h : j = fav
  · subst j
    simp
  · rw [ite_eq_right h]
    ring

private lemma exp_slope (r : ℝ) : HasDerivAt (fun t : ℝ => Real.exp (-r * t)) (-r) 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (-r)).exp

private lemma favorite_slope (s : ℝ) (hs : 0 ≤ s) (fav i : Fin 20) :
    HasDerivAt (fun t => profileFav (profileH s) (Real.exp (-(profileA s + profileB s) * t)) fav i)
      (if i = fav then -profileA s else profileB s) 0 := by
  have hb := profile_balance s hs
  unfold profileFav
  apply (((exp_slope (profileA s + profileB s)).const_mul
    ((if i = fav then 1 else 0) - profileH s)).const_add (profileH s)).congr_deriv
  split <;> linarith

theorem profile_generator (s : ℝ) (hs : 0 ≤ s) (fav i j : Fin 20) :
    HasDerivAt (fun t => profileTransition s t fav i j) (profileGenerator s fav i j) 0 := by
  have hd := favorite_slope s hs fav i
  by_cases hj : j = fav
  · subst j
    simp only [profileTransition, profileRow, profileGenerator, ite_true]
    exact hd
  · simp only [profileTransition, profileRow, ite_eq_right hj]
    apply (((hd.const_sub 1).div_const 19).fun_add
      ((exp_slope (1 + profileB s)).const_mul
        ((if i = j then 1 else 0) - (1 - (if i = fav then 1 else 0)) / 19))).congr_deriv
    unfold profileGenerator
    by_cases hi : i = fav
    · subst i
      simp [hj, Ne.symm hj]
    · by_cases eq : i = j <;> simp [hi, hj, eq, Ne.symm] <;> ring

theorem profile_stationary (h e f : ℝ) (fav j : Fin 20) :
    (∑ i, (if i = fav then h else (1 - h) / 19) * profileRow h e f fav i j) =
      if j = fav then h else (1 - h) / 19 := by
  have root (i : Fin 20) : profileRow h 0 0 fav fav i =
      if i = fav then h else (1 - h) / 19 := by simp [profileRow, profileFav]
  simpa only [zero_mul, root] using profile_row_composition h 0 0 e f fav fav j

theorem profile_mean_rate (s : ℝ) (fav : Fin 20) :
    (∑ i, (if i = fav then profileH s else (1 - profileH s) / 19) *
      (-profileGenerator s fav i i)) =
      profileH s * profileA s + (1 - profileH s) * (18 / 19 + profileB s) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ fav)]
  have rest : (∑ i ∈ Finset.univ.erase fav, (if i = fav then profileH s else
      (1 - profileH s) / 19) * (-profileGenerator s fav i i)) =
      ∑ _i ∈ Finset.univ.erase fav, (1 - profileH s) / 19 * (18 / 19 + profileB s) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [profileGenerator, (Finset.mem_erase.mp hi).1]
  rw [rest]
  norm_num [Finset.card_erase_of_mem, profileGenerator]
  ring

theorem profile_mean_positive (s : ℝ) (hs : 0 ≤ s) :
    0 < profileH s * profileA s + (1 - profileH s) * (18 / 19 + profileB s) := by
  obtain ⟨ha, _, hb⟩ := profile_rates s hs
  have hp := Real.exp_pos s
  rw [profile_frequency s hs]
  have h : 0 < 1 - Real.exp s / (19 + Real.exp s) :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  positivity

theorem profile_generator_balance (s : ℝ) (hs : 0 ≤ s) (fav i j : Fin 20) :
    (if i = fav then profileH s else (1 - profileH s) / 19) * profileGenerator s fav i j =
    (if j = fav then profileH s else (1 - profileH s) / 19) * profileGenerator s fav j i := by
  by_cases hi : i = fav
  · subst i
    by_cases hj : j = fav
    · subst j
      rfl
    · simp [profileGenerator, hj]
      linarith [profile_balance s hs]
  · by_cases hj : j = fav
    · subst j
      simp [profileGenerator, hi]
      linarith [profile_balance s hs]
    · simp only [profileGenerator, ite_eq_right hi, ite_eq_right hj, eq_comm (a := i) (b := j)]

theorem profile_neutral (t : ℝ) (fav i j : Fin 20) :
    profileTransition 0 t fav i j =
      kernel (fun _ => 1 / 20) (Real.exp (-t / (19 / 20))) i j := by
  have exponent : -(1 + 1 / 19) * t = -t / (19 / 20) := by ring
  simp only [profileTransition, profileH, profileA, profileB, ite_true, exponent,
    profileRow, profileFav, kernel, centered]
  by_cases hj : j = fav
  · subst j
    rw [ite_eq_left rfl]
    ring
  · rw [ite_eq_right hj]
    ring

end HeterotachyAlignment
