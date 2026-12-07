module

public import ViterbiGumbel.Defs

@[expose] public section

set_option autoImplicit false

namespace ViterbiGumbel

open scoped BigOperators Topology
open Classical Filter

theorem flank_loop_bounds {L : ℕ} (hL : 0 < L) (q : ℝ) (hq : hitMode q) :
    0 < flankLoop L q ∧ flankLoop L q < 1 ∧ 0 ≤ repeatFactor L q := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hq' : 0 ≤ q ∧ q < 1 := by
    rcases hq with rfl | rfl <;> norm_num
  have htail : 0 ≤ q / (1-q) := div_nonneg hq'.1 (sub_nonneg.mpr hq'.2.le)
  have hden : 0 < (L : ℝ) + 2 + q/(1-q) := by linarith
  have hP : flankLoop L q < 1 := (div_lt_iff₀ hden).mpr (by linarith)
  exact ⟨div_pos hL' hden, hP, mul_nonneg hq'.1 (sub_nonneg.mpr hP.le)⟩

theorem one_domain_reduction {L : ℕ} (hL : 0 < L)
    (q : ℝ) (hq : hitMode q) (W : Interval L → ℝ)
    (hW : ∀ I, 0 ≤ W I) (hsmall : repeatFactor L q * oneDomainMax q W ≤ 1) :
    viterbiOdds q W = layoutFactor L q * oneDomainMax q W := by
  let f (I : Interval L) := W I / (flankLoop L q)^intervalLength I
  let U := oneDomainMax q W
  let c := repeatFactor L q
  let value (F : Finset (Interval L)) := c^(F.card-1) * ∏ I ∈ F, f I
  have hp : 0 < flankLoop L q := (flank_loop_bounds hL q hq).1
  have hc : 0 ≤ c := (flank_loop_bounds hL q hq).2.2
  have hf (I : Interval L) : 0 ≤ f I := div_nonneg (hW I) (pow_nonneg hp.le _)
  have hI : (intervals L).Nonempty := by
    let i : Fin L := ⟨0,hL⟩
    exact ⟨(i,i), by simp [intervals]⟩
  have hbound (I : Interval L) (hi : I ∈ intervals L) : f I ≤ U := by
    change f I ≤ finiteMax (intervals L) f
    simp only [finiteMax, dite_eq_left hI]
    exact Finset.le_sup' f hi
  obtain ⟨I, hmem, hbest⟩ := Finset.exists_mem_eq_sup' hI f
  have hb : U = f I := by
    change finiteMax (intervals L) f = f I
    simpa only [finiteMax, dite_eq_left hI] using hbest
  have hU : 0 ≤ U := hb ▸ hf I
  have hsingle : {I} ∈ layouts L := by
    have hi : I.1 ≤ I.2 := (Finset.mem_filter.mp hmem).2
    unfold layouts
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty _, ?_, ?_⟩
    · intro J hj
      simpa only [Finset.mem_singleton.mp hj] using hi
    · intro J hj K hk hne
      exact (hne ((Finset.mem_singleton.mp hj).trans (Finset.mem_singleton.mp hk).symm)).elim
  have hF : (layouts L).Nonempty := ⟨{I}, hsingle⟩
  have hlim (F : Finset (Interval L)) (hmem : F ∈ layouts L) : value F ≤ U := by
    have hvalid := (Finset.mem_filter.mp hmem).2
    have hnet : ∀ I ∈ F, f I ≤ U := fun J hj =>
      hbound J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalid.2.1 J hj⟩)
    have hprod := Finset.prod_le_prod₀ (s := F) (g := fun _ => U)
      (fun J _ => hf J) hnet
    rw [Finset.prod_const] at hprod
    have hcard : F.card - 1 + 1 = F.card := Nat.sub_add_cancel (Finset.card_pos.mpr hvalid.1)
    calc
      value F ≤ c^(F.card-1) * U^F.card := mul_le_mul_of_nonneg_left hprod (pow_nonneg hc _)
      _ = U * (c*U)^(F.card-1) := by
        rw [show U^F.card = U^(F.card-1+1) by rw [hcard], pow_succ, mul_pow]
        ring
      _ ≤ U := by
        have hpow := pow_le_one₀ (mul_nonneg hc hU) hsmall (n := F.card-1)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hU
  change layoutFactor L q * finiteMax (layouts L) value = layoutFactor L q * U
  congr 1
  simp only [finiteMax, dite_eq_left hF]
  apply le_antisymm (Finset.sup'_le hF value hlim)
  have he : value {I} = U := by simp [value, hb]
  exact he ▸ Finset.le_sup' value hsingle

theorem segment_shift_bound {A : Type} {L : ℕ} (Y : A → ℝ) (d e : ℝ)
    (least most : ℕ) (x : Fin L → A) :
    |segmentMax Y d least most x - segmentMax Y e least most x| ≤ (most : ℝ) * |d-e| := by
  let eligible := (intervals L).filter fun I => least ≤ intervalLength I ∧ intervalLength I ≤ most
  let score (u : ℝ) (I : Interval L) := ∑ i ∈ intervalPositions I, (Y (x i) + u)
  have hdir (u v : ℝ) :
      segmentMax Y u least most x ≤ segmentMax Y v least most x + (most : ℝ)*|u-v| := by
    let D := (most : ℝ)*|u-v|
    have hD : 0 ≤ D := by positivity
    change max 0 (finiteMax eligible (score u)) ≤ max 0 (finiteMax eligible (score v)) + D
    by_cases hne : eligible.Nonempty
    · simp only [finiteMax, dite_eq_left hne]
      apply max_le
      · exact add_nonneg (le_max_left _ _) hD
      · apply Finset.sup'_le hne
        intro I hI
        have hl := ((Finset.mem_filter.mp hI).2).2
        have hc : (intervalPositions I).card = intervalLength I := by
          simpa only [intervalPositions, intervalLength] using Fin.card_Icc I.1 I.2
        have heq : score u I - score v I = (intervalLength I : ℝ) * (u-v) := by
          unfold score
          rw [← Finset.sum_sub_distrib]
          calc
            _ = (intervalPositions I).sum (fun _ => u-v) :=
              Finset.sum_congr rfl (fun i _ => by ring)
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hc]
        have hmul : (intervalLength I : ℝ) * (u-v) ≤ D :=
          (mul_le_mul_of_nonneg_left (le_abs_self (u-v)) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (abs_nonneg _))
        calc
          score u I = score v I + (intervalLength I : ℝ) * (u-v) := by linarith only [heq]
          _ ≤ max 0 (eligible.sup' hne (score v)) + D := by
            exact add_le_add ((Finset.le_sup' (score v) hI).trans (le_max_right _ _)) hmul
    · simpa only [finiteMax, dite_eq_right hne, max_self, zero_add] using hD
  have h₁ := hdir d e
  have h₂ := hdir e d
  rw [abs_sub_comm e d] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

private theorem multiplier_pos (α : ℝ) (a : Fin 3) : 0 < multiplier α a := by
  unfold multiplier
  apply Real.rpow_pos_of_pos
  fin_cases a <;> norm_num [baseMultiplier]

private theorem multiplier_pair_lt_two (α : ℝ) (hα : 1 < α) :
    multiplier α 0 + multiplier α 1 < 2 := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  let p : ℝ := 1/α
  have hp : 0 < p := one_div_pos.mpr hα₀
  have hp' : p < 1 := (div_lt_iff₀ hα₀).mpr (by linarith)
  obtain ⟨_, hconc⟩ := Real.strictConcaveOn_rpow hp hp'
  have hmid := hconc (show (49/25 : ℝ) ∈ Set.Ici 0 by norm_num) (show (1/25 : ℝ) ∈ Set.Ici 0 by norm_num)
    (by norm_num) (show 0 < (1/2 : ℝ) by norm_num) (show 0 < (1/2 : ℝ) by norm_num) (by norm_num)
  have hform (a : Fin 3) :
      multiplier α a = Real.rpow ((baseMultiplier a)^2) p := by
    have hb : 0 ≤ baseMultiplier a := by fin_cases a <;> norm_num [baseMultiplier]
    change (baseMultiplier a) ^ (2/α : ℝ) = ((baseMultiplier a)^2) ^ p
    have he : (2/α : ℝ) = ((2 : ℕ) : ℝ) * p := by simp [p, div_eq_mul_inv]
    rw [he, Real.rpow_mul hb, Real.rpow_natCast]
  have hzero : (baseMultiplier (0 : Fin 3))^2 = (49/25 : ℝ) := by norm_num [baseMultiplier]
  have hone : (baseMultiplier (1 : Fin 3))^2 = (1/25 : ℝ) := by norm_num [baseMultiplier]
  rw [hform 0, hform 1, hzero, hone]
  simp only [smul_eq_mul, show (1/2 : ℝ)*(49/25) + (1/2)*(1/25) = 1 by norm_num, Real.one_rpow] at hmid
  change (49/25 : ℝ)^p + (1/25 : ℝ)^p < 2
  linarith only [hmid]

private theorem multiplier_one (α : ℝ) : multiplier α 2 = 1 := by
  norm_num [multiplier, baseMultiplier]

private theorem multiplier_root (α : ℝ) (hα : 0 < α) (a : Fin 3) :
    Real.rpow (multiplier α a) α = (baseMultiplier a)^2 := by
  have hb : 0 ≤ baseMultiplier a := by fin_cases a <;> norm_num [baseMultiplier]
  change ((baseMultiplier a) ^ (2/α : ℝ)) ^ α = _
  rw [← Real.rpow_mul hb, div_mul_cancel₀ _ (ne_of_gt hα)]
  exact Real.rpow_natCast _ 2

private theorem multiplier_moments (α : ℝ) (hα : 1 < α) :
    0 < rho α ∧ rho α < 1 ∧
      (∑ a : Fin 3, nullLetter a * Real.rpow (multiplier α a) α) = 1 := by
  have hR : rho α = (multiplier α 0 + multiplier α 1)/4 + 1/2 := by
    simp only [rho, Fin.sum_univ_three, multiplier_one]
    norm_num [nullLetter]
    ring
  rw [hR]
  constructor
  · linarith [multiplier_pos α 0, multiplier_pos α 1]
  constructor
  · linarith [multiplier_pair_lt_two α hα]
  · simp_rw [multiplier_root α (zero_lt_one.trans hα)]
    norm_num [Fin.sum_univ_three, nullLetter, baseMultiplier]

private theorem separated_logs {m n : ℕ} (hm : 0 < m) :
    (m : ℝ) * Real.log (7/5) ≠ (n : ℝ) * Real.log 5 := by
  intro he
  have hpow : (7/5 : ℝ)^m = (5 : ℝ)^n := by
    simpa only [Real.exp_natCast_mul, Real.exp_log (by norm_num : 0 < (7/5 : ℝ)),
      Real.exp_log (by norm_num : 0 < (5 : ℝ))] using congrArg Real.exp he
  rw [div_pow] at hpow
  have he' := (div_eq_iff (pow_ne_zero m (by norm_num : (5 : ℝ) ≠ 0))).mp hpow
  rw [← pow_add] at he'
  have hn : 7^m = 5^(n+m) := by exact_mod_cast he'
  have hd : 7 ∣ 5^(n+m) := hn ▸ dvd_pow_self 7 (Nat.ne_of_gt hm)
  exact (by decide : ¬ 7 ∣ 5) ((by decide : Nat.Prime 7).dvd_of_dvd_pow hd)

theorem multiplier_properties (α : ℝ) (hα : 1 < α) :
    0 < rho α ∧ rho α < 1 ∧
      nonlattice nullLetter (fun a => Real.log (multiplier α a)) ∧
      (∑ a : Fin 3, nullLetter a * Real.rpow (multiplier α a) α) = 1 := by
  obtain ⟨hr₀, hr₁, hm⟩ := multiplier_moments α hα
  refine ⟨hr₀, hr₁, ?_, hm⟩
  intro offset span hs
  by_contra! hlat
  obtain ⟨i, hi⟩ := hlat 0 (by norm_num [nullLetter])
  obtain ⟨j, hj⟩ := hlat 1 (by norm_num [nullLetter])
  obtain ⟨k, hk⟩ := hlat 2 (by norm_num [nullLetter])
  have hi' : (2/α) * Real.log (7/5) = offset + (i : ℝ)*span := by
    simpa [multiplier, baseMultiplier, Real.log_rpow (by norm_num : (0 : ℝ) < 7/5)] using hi
  have hj' : (2/α) * (-Real.log 5) = offset + (j : ℝ)*span := by
    have ht : multiplier α 1 = (1/5 : ℝ)^(2/α : ℝ) := by norm_num [multiplier, baseMultiplier]
    rw [ht, Real.log_rpow (by norm_num : (0 : ℝ) < 1/5),
      Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0),
      Real.log_one, zero_sub] at hj
    exact hj
  have hk' : 0 = offset + (k : ℝ)*span := by simpa [multiplier_one] using hk
  have hi0 : (2/α)*Real.log (7/5) = ((i : ℝ)-(k : ℝ))*span := by linarith
  have hj0 : (2/α)*Real.log 5 = ((k : ℝ)-(j : ℝ))*span := by linarith
  have hscl : 0 < (2 : ℝ)/α := by positivity
  have hA : 0 < Real.log (7/5) := Real.log_pos (by norm_num)
  have hB : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hiPos : 0 < (i : ℝ)-(k : ℝ) := by
    have h := mul_pos hscl hA
    rw [hi0] at h
    exact pos_of_mul_pos_left h hs.le
  have hjPos : 0 < (k : ℝ)-(j : ℝ) := by
    have h := mul_pos hscl hB
    rw [hj0] at h
    exact pos_of_mul_pos_left h hs.le
  let n := (i-k).toNat
  let m := (k-j).toNat
  have hin : 0 < i-k := by exact_mod_cast hiPos
  have hjm : 0 < k-j := by exact_mod_cast hjPos
  have hnCast : (n : ℝ) = (i : ℝ)-(k : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hin.le : (n : ℤ) = i-k)
  have hmCast : (m : ℝ) = (k : ℝ)-(j : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hjm.le : (m : ℤ) = k-j)
  have hmPos : 0 < m := by
    exact_mod_cast (show (0 : ℝ) < (m : ℝ) by rw [hmCast]; exact hjPos)
  rw [← hnCast] at hi0
  rw [← hmCast] at hj0
  have he : (2/α) * ((m : ℝ)*Real.log (7/5) - (n : ℝ)*Real.log 5) = 0 := by
    linear_combination (m : ℝ)*hi0 - (n : ℝ)*hj0
  exact separated_logs hmPos (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (ne_of_gt hscl)))

theorem multiplier_negative_drift (α : ℝ) (hα : 1 < α) :
    (∑ a : Fin 3, nullLetter a * Real.log (multiplier α a)) < 0 := by
  have hsum : ∑ a : Fin 3, nullLetter a = 1 := by norm_num [Fin.sum_univ_three, nullLetter]
  have hR (a : Fin 3) : 0 ≤ nullLetter a := by
    unfold nullLetter
    split <;> norm_num
  calc
    _ ≤ ∑ a : Fin 3, nullLetter a * (multiplier α a - 1) :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (multiplier_pos α a)) (hR a))
    _ = rho α - 1 := by simp [mul_sub, Finset.sum_sub_distrib, rho, hsum]
    _ < 0 := sub_neg.mpr (multiplier_moments α hα).2.1

theorem background_insert_odds (α : ℝ) (hα : 1 < α) :
    0 < homogeneousLoop α ∧ homogeneousLoop α < 1 ∧
      (∑ a : Fin 3, homogeneousNull α a * Real.rpow (multiplier α a) α) = 1 ∧
      ∀ a : Fin 3, (1-homogeneousLoop α)/(homogeneousLoop α * multiplier α a) < 1 := by
  let b := multiplier α 1
  let δ := rareWeight α
  let ρ := homogeneousLoop α
  have hb : 0 < b := multiplier_pos α 1
  have hd : 0 < δ := div_pos hb (by positivity)
  have hδ : δ < 1 := by
    change b/(2*(1+b)) < 1
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hr : ρ = δ/2 * (multiplier α 0 + multiplier α 1) + (1-δ) := by
    simp only [ρ, homogeneousLoop, Fin.sum_univ_three, multiplier_one]
    norm_num [homogeneousNull, δ]
    ring
  have ht : 0 < multiplier α 0 + multiplier α 1 := add_pos (multiplier_pos α 0) hb
  have hlower : 1-δ < ρ := by
    rw [hr]
    linarith [mul_pos (half_pos hd) ht]
  have hr₀ : 0 < ρ := (sub_pos.mpr hδ).trans hlower
  have hr₁ : ρ < 1 := by
    rw [hr]
    nlinarith [mul_pos hd (sub_pos.mpr (multiplier_pair_lt_two α hα))]
  refine ⟨hr₀, hr₁, ?_, ?_⟩
  · simp_rw [multiplier_root α (zero_lt_one.trans hα)]
    norm_num [Fin.sum_univ_three, homogeneousNull, baseMultiplier]
    ring
  · intro a
    have hbd : δ * (2*(1+b)) = b := (div_mul_cancel₀ _ (by positivity))
    have hloss : δ < b*(1-δ) := by nlinarith
    have hmin : b ≤ multiplier α a := by
      apply Real.rpow_le_rpow
      · norm_num [baseMultiplier]
      · fin_cases a <;> norm_num [baseMultiplier]
      · positivity
    change (1-ρ)/(ρ * multiplier α a) < 1
    apply (div_lt_iff₀ (mul_pos hr₀ (multiplier_pos _ _))).mpr
    have hh := hloss.trans (mul_lt_mul_of_pos_left hlower hb)
    have hg := mul_le_mul_of_nonneg_left hmin hr₀.le
    nlinarith

theorem ungapped_log_odds_moment {A : Type} [Fintype A] (r Q : A → ℝ)
    (hr : ∀ a, 0 < r a) (hQ : ∀ a, 0 < Q a) (hQsum : ∑ a, Q a = 1) :
    (∑ a, r a * Real.exp (Real.log (Q a / r a))) = 1 := by
  rw [← hQsum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Real.exp_log (div_pos (hQ a) (hr a))]
  field_simp [ne_of_gt (hr a)]

end ViterbiGumbel
