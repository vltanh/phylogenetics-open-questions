import EvolutionaryDistortion.Rigidity

noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace EvolutionaryDistortion

variable {J : Type*} [Fintype J] [Nonempty J]

theorem mass_pos (M : RateMixture J) (t : ℝ) : 0 < M.mass t := by
  unfold RateMixture.mass
  exact Finset.sum_pos (fun j _ => mul_pos (M.weight_pos j) (Real.exp_pos _)) Finset.univ_nonempty

theorem mass_zero (M : RateMixture J) : M.mass 0 = 1 := by
  simpa [RateMixture.mass] using M.total_weight

theorem moment_zero (M : RateMixture J) (t : ℝ) : M.moment 0 t = M.mass t := by
  simp [RateMixture.moment, RateMixture.mass]

theorem moment_derivative (M : RateMixture J) (k : ℕ) (t : ℝ) :
    HasDerivAt (M.moment k) (-M.moment (k+1) t) t := by
  have hterm : ∀ j : J, HasDerivAt
      (fun s => M.weight j * Real.exp (-M.rate j*s) * M.rate j^k)
      (-(M.weight j * Real.exp (-M.rate j*t) * M.rate j^(k+1))) t := by
    intro j
    convert ((((hasDerivAt_id t).const_mul (-M.rate j)).exp.const_mul (M.weight j)).mul_const
      (M.rate j^k)) using 1 <;> simp [pow_succ] <;> ring
  have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset J)) (fun j _ => hterm j)
  change HasDerivAt (fun s => ∑ j, M.weight j * Real.exp (-M.rate j * s) * M.rate j ^ k)
    (-(∑ j, M.weight j * Real.exp (-M.rate j * t) * M.rate j ^ (k + 1))) t
  simpa only [← Finset.sum_neg_distrib] using h

theorem mass_derivative (M : RateMixture J) (t : ℝ) :
    HasDerivAt M.mass (-M.moment 1 t) t := by
  have hfun : M.moment 0 = M.mass := funext (moment_zero M)
  simpa only [hfun, zero_add] using moment_derivative M 0 t

theorem profile_derivative (M : RateMixture J) (t : ℝ) :
    HasDerivAt M.profile (M.effective t) t := by
  have h := ((mass_derivative M t).log (ne_of_gt (mass_pos M t))).fun_neg
  change HasDerivAt (fun x => -Real.log (M.mass x)) (M.moment 1 t / M.mass t) t
  simpa only [neg_div, neg_neg] using h

theorem variance_formula (M : RateMixture J) (t : ℝ) :
    M.variance t = M.moment 2 t/M.mass t - (M.effective t)^2 := by
  have hexpand :
      (∑ j, M.weight j * Real.exp (-M.rate j*t) * (M.rate j-M.effective t)^2) =
      M.moment 2 t - 2*M.effective t*M.moment 1 t + (M.effective t)^2*M.mass t := by
    calc
      _ = ∑ j, (M.weight j*Real.exp (-M.rate j*t)*M.rate j^2 -
          (2*M.effective t)*(M.weight j*Real.exp (-M.rate j*t)*M.rate j^1) +
          (M.effective t)^2*(M.weight j*Real.exp (-M.rate j*t))) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          RateMixture.moment, RateMixture.mass]
  unfold RateMixture.variance
  rw [hexpand]
  unfold RateMixture.effective
  field_simp [ne_of_gt (mass_pos M t)]
  <;> ring

theorem variance_nonneg (M : RateMixture J) (t : ℝ) : 0 ≤ M.variance t := by
  apply div_nonneg
  · exact Finset.sum_nonneg (fun j _ => mul_nonneg
      (le_of_lt (mul_pos (M.weight_pos j) (Real.exp_pos _))) (sq_nonneg _))
  · exact le_of_lt (mass_pos M t)

theorem effective_nonneg (M : RateMixture J) (t : ℝ) : 0 ≤ M.effective t := by
  apply div_nonneg
  · exact Finset.sum_nonneg (fun j _ => mul_nonneg
      (le_of_lt (mul_pos (M.weight_pos j) (Real.exp_pos _)))
      (by simpa using M.rate_nonneg j))
  · exact le_of_lt (mass_pos M t)

/-- The derivative is minus the variance under the posterior rate weights. -/
theorem effective_derivative (M : RateMixture J) (t : ℝ) :
    HasDerivAt M.effective (-M.variance t) t := by
  have h := (moment_derivative M 1 t).div (mass_derivative M t) (ne_of_gt (mass_pos M t))
  apply h.congr_deriv
  rw [variance_formula]
  unfold RateMixture.effective
  field_simp [ne_of_gt (mass_pos M t)]
  <;> ring

theorem effective_antitone (M : RateMixture J) : Antitone M.effective := by
  exact antitone_of_hasDerivAt_nonpos (effective_derivative M)
    (fun t => neg_nonpos.mpr (variance_nonneg M t))

theorem profile_monotone (M : RateMixture J) : Monotone M.profile := by
  exact monotone_of_hasDerivAt_nonneg (profile_derivative M) (effective_nonneg M)

theorem effective_at_zero (M : RateMixture J) : M.effective 0 = ∑ j, M.weight j*M.rate j := by
  simp [RateMixture.effective, RateMixture.moment, mass_zero]

/-- Exact optimal constants, including the endpoints, are the two tilted means. -/
theorem mixture_calibration_iff (M : RateMixture J) (L H a b : ℝ)
    (hL : 0 ≤ L) (hLH : L < H) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Calibration3 M.profile L H a b ↔ a ≤ M.effective H ∧ M.effective L ≤ b := by
  rw [calibration_iff_secants M.profile L H a b hL ha hb
    ((profile_monotone M).monotoneOn (Icc L H)),
    secants_iff_derivatives M.profile M.effective L H a b hLH (fun x _ => profile_derivative M x)]
  constructor
  · intro h
    exact ⟨(h H ⟨hLH.le, le_rfl⟩).1, (h L ⟨le_rfl, hLH.le⟩).2⟩
  · rintro ⟨haH, hLb⟩ t ht
    exact ⟨haH.trans (effective_antitone M ht.2), (effective_antitone M ht.1).trans hLb⟩

/-- Sharp calibration in every finite dimension, hence for any number of taxa. -/
theorem mixture_distance_bounds {I : Type*} [Fintype I] [Nonempty I]
    (M : RateMixture J) (L H : ℝ) (hLH : L < H)
    (u v : I → ℝ) (hu : InInterval L H u) (hv : InInterval L H v)
    (hdiam : finiteMax u = finiteMax v) :
    M.effective H*tropical u v ≤ hilbert (M.mass ∘ u) (M.mass ∘ v) ∧
      hilbert (M.mass ∘ u) (M.mass ∘ v) ≤ M.effective L*tropical u v := by
  rw [hilbert_logKernel]
  apply common_diameter_calibration M.profile L H (M.effective H) (M.effective L)
    (effective_nonneg M H) (effective_nonneg M L) _ u v hu hv hdiam
  apply (secants_iff_derivatives M.profile M.effective L H _ _ hLH (fun x _ => profile_derivative M x)).mpr
  intro t ht
  exact ⟨effective_antitone M ht.2, effective_antitone M ht.1⟩

theorem minimum_rate_bound (M : RateMixture J) (r : ℝ) (hr : ∀ j, r ≤ M.rate j) (t : ℝ) :
    r ≤ M.effective t := by
  apply (le_div_iff₀ (mass_pos M t)).mpr
  unfold RateMixture.mass RateMixture.moment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_left (hr j)
    (le_of_lt (mul_pos (M.weight_pos j) (Real.exp_pos (-M.rate j*t))))
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

/-- The tilted mean converges to the smallest supported rate. -/
theorem effective_limit (M : RateMixture J) (k : J) (hk : ∀ j, M.rate k ≤ M.rate j) :
    Tendsto M.effective atTop (𝓝 (M.rate k)) := by
  classical
  let r := M.rate k
  let z : ℝ := ∑ j, if M.rate j=r then M.weight j else 0
  have hz : 0 < z := by
    have h := Finset.single_le_sum (s := (Finset.univ : Finset J))
      (f := fun j => if M.rate j=r then M.weight j else 0)
      (fun j _ => by split_ifs; exacts [(M.weight_pos j).le, le_refl 0]) (Finset.mem_univ k)
    have hk' : M.rate k = r := rfl
    simp only [if_pos hk'] at h
    exact (M.weight_pos k).trans_le h
  have he : ∀ j, Tendsto (fun t : ℝ => Real.exp (-(M.rate j-r)*t)) atTop
      (𝓝 (if M.rate j=r then (1 : ℝ) else 0)) := by
    intro j
    by_cases hj : M.rate j=r
    · simpa [hj] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1))
    · have hd : 0 < M.rate j-r := sub_pos.mpr (lt_of_le_of_ne (hk j) (Ne.symm hj))
      rw [if_neg hj]
      exact Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith : -(M.rate j-r)<0) tendsto_id)
  let Z := fun t : ℝ => ∑ j, M.weight j*Real.exp (-(M.rate j-r)*t)
  let N := fun t : ℝ => ∑ j, M.weight j*M.rate j*Real.exp (-(M.rate j-r)*t)
  have hZ : Tendsto Z atTop (𝓝 z) := by
    have h := tendsto_finsetSum (Finset.univ : Finset J) (fun j _ => (he j).const_mul (M.weight j))
    simpa [Z, z, mul_ite] using h
  have hN : Tendsto N atTop (𝓝 (r*z)) := by
    have h := tendsto_finsetSum (Finset.univ : Finset J)
      (fun j _ => (he j).const_mul (M.weight j*M.rate j))
    have heq : (∑ j, M.weight j*M.rate j*(if M.rate j=r then (1 : ℝ) else 0)) = r*z := by
      dsimp [z]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : M.rate j=r <;> simp [hj] <;> ring
    simpa only [N, heq] using h
  have hfactor : ∀ j t, Real.exp (-(M.rate j-r)*t) = Real.exp (r*t)*Real.exp (-M.rate j*t) := by
    intro j t
    rw [← Real.exp_add]
    congr 1
    ring
  have heq : ∀ t, M.effective t = N t/Z t := by
    intro t
    have hZ' : Z t = Real.exp (r*t)*M.mass t := by
      dsimp [Z, RateMixture.mass]
      simp_rw [hfactor]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hN' : N t = Real.exp (r*t)*M.moment 1 t := by
      dsimp [N, RateMixture.moment]
      simp_rw [hfactor]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hZ', hN']
    unfold RateMixture.effective
    field_simp [ne_of_gt (Real.exp_pos (r*t)), ne_of_gt (mass_pos M t)]
    <;> ring
  have h := hN.div hZ (ne_of_gt hz)
  have hlim : r*z/z = r := by field_simp [ne_of_gt hz]
  rw [hlim] at h
  exact h.congr (fun t => (heq t).symm)

/-- A positive uniform lower calibration exists exactly when no supported rate is zero. -/
theorem uniform_lower_iff (M : RateMixture J) (k : J) (hk : ∀ j, M.rate k ≤ M.rate j)
    (a : ℝ) (ha : 0 ≤ a) :
    (∀ H, 0 < H → Calibration3 M.profile 0 H a (M.effective 0)) ↔ a ≤ M.rate k := by
  constructor
  · intro h
    apply ge_of_tendsto (effective_limit M k hk)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with H hH
    exact ((mixture_calibration_iff M 0 H a (M.effective 0) (by norm_num) hH ha
      (effective_nonneg M 0)).mp (h H hH)).1
  · intro h H hH
    apply (mixture_calibration_iff M 0 H a (M.effective 0) (by norm_num) hH ha
      (effective_nonneg M 0)).mpr
    exact ⟨h.trans (minimum_rate_bound M (M.rate k) hk H), le_rfl⟩

theorem variance_zero_rates (M : RateMixture J) (t : ℝ) (hz : M.variance t=0) :
    ∀ i j, M.rate i=M.rate j := by
  have hsum : (∑ j, M.weight j*Real.exp (-M.rate j*t)*(M.rate j-M.effective t)^2)=0 := by
    have h := hz
    unfold RateMixture.variance at h
    exact (div_eq_zero_iff.mp h).resolve_right (ne_of_gt (mass_pos M t))
  have heq : ∀ j, M.rate j=M.effective t := by
    intro j
    have hnon : ∀ i, 0 ≤ M.weight i*Real.exp (-M.rate i*t)*(M.rate i-M.effective t)^2 := by
      intro i
      exact mul_nonneg (le_of_lt (mul_pos (M.weight_pos i) (Real.exp_pos _))) (sq_nonneg _)
    have hle := Finset.single_le_sum (s := (Finset.univ : Finset J))
      (fun i _ => hnon i) (Finset.mem_univ j)
    rw [hsum] at hle
    have he := le_antisymm hle (hnon j)
    have hsq := (mul_eq_zero.mp he).resolve_left
      (ne_of_gt (mul_pos (M.weight_pos j) (Real.exp_pos _)))
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  intro i j
  exact (heq i).trans (heq j).symm

/-- Every nonconstant finite rate mixture has strictly decreasing effective rate. -/
theorem effective_strictAnti (M : RateMixture J) (hmix : ∃ i j, M.rate i ≠ M.rate j) :
    StrictAnti M.effective := by
  apply strictAnti_of_deriv_neg
  intro t
  rw [(effective_derivative M t).deriv]
  have hpos : 0 < M.variance t := by
    have hn : M.variance t ≠ 0 := by
      intro hz
      obtain ⟨i, j, hij⟩ := hmix
      exact hij (variance_zero_rates M t hz i j)
    exact lt_of_le_of_ne (variance_nonneg M t) hn.symm
  linarith

/-- Within finite mixtures, projective compatibility is equivalent to a single rate. -/
theorem mixture_shift_iff_constant (M : RateMixture J) :
    ShiftCompatible M.profile ↔ ∃ c, ∀ j, M.rate j=c := by
  have hg0 : M.profile 0=0 := by simp [RateMixture.profile, logKernel, mass_zero]
  rw [shift_rigidity M.profile hg0 ((profile_monotone M).monotoneOn (Ici 0))]
  constructor
  · rintro ⟨c, _, hg⟩
    have heff : ∀ t, 0 < t → M.effective t=c := by
      intro t ht
      have hev : M.profile =ᶠ[𝓝 t] (fun x => c*x) := by
        filter_upwards [eventually_gt_nhds ht] with x hx
        exact hg x hx.le
      have hd : HasDerivAt M.profile c t := by
        simpa using ((hasDerivAt_id t).const_mul c).congr_of_eventuallyEq hev
      exact (profile_derivative M t).unique hd
    have hev : M.effective =ᶠ[𝓝 (1 : ℝ)] (fun _ => c) := by
      filter_upwards [eventually_gt_nhds (show (0 : ℝ)<1 by norm_num)] with x hx
      exact heff x hx
    have hd : HasDerivAt M.effective 0 1 := (hasDerivAt_const (1 : ℝ) c).congr_of_eventuallyEq hev
    have hz : M.variance 1=0 := by
      have h := (effective_derivative M 1).unique hd
      linarith
    obtain ⟨k⟩ := ‹Nonempty J›
    exact ⟨M.rate k, fun j => variance_zero_rates M 1 hz j k⟩
  · rintro ⟨c, hc⟩
    obtain ⟨k⟩ := ‹Nonempty J›
    have hc0 : 0 ≤ c := by simpa [hc k] using M.rate_nonneg k
    refine ⟨c, hc0, ?_⟩
    intro t _
    have hm : M.mass t=Real.exp (-c*t) := by
      unfold RateMixture.mass
      simp_rw [hc]
      rw [← Finset.sum_mul, M.total_weight, one_mul]
    simp [RateMixture.profile, logKernel, hm]

end EvolutionaryDistortion
