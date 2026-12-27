module

public import NetworkFit.Defs

@[expose] public section

namespace NetworkFit

open scoped Topology

/-- The contrast chart is the published mixture of two coalescent tree rays. -/
theorem cycle_formula (g x y : ℝ) :
    cycleCF g x y =
      ![((1-g)*x+g*y)/3,
        (1-g)*(1-2*x/3)+g*y/3,
        (1-g)*x/3+g*(1-2*y/3)] := by
  funext i
  fin_cases i <;> simp [cycleCF] <;> ring

theorem cycle_interior (g x y : ℝ) (h : StochasticCycle g x y) :
    CycleInterior (cycleCF g x y) := by
  rcases h with ⟨hg0, hg1, hx0, hx1, hy0, hy1⟩
  have ha := mul_pos (sub_pos.mpr hg1) (sub_pos.mpr hx1)
  have hb := mul_pos hg0 (sub_pos.mpr hy1)
  have hr := add_pos (mul_pos (sub_pos.mpr hg1) hx0) (mul_pos hg0 hy0)
  unfold CycleInterior cycleCF
  dsimp
  constructor
  · nlinarith
  constructor
  · linarith
  constructor
  · linarith
  · ring

theorem cycle_interior_wedge (p : Fin 3 → ℝ) (h : CycleInterior p) :
    CycleWedge p := by
  rcases h with ⟨h0, h1, h2, hs⟩
  refine ⟨?_, hs, h1.le, h2.le⟩
  intro i
  fin_cases i <;> dsimp <;> linarith

theorem cycle_recover (p : Fin 3 → ℝ) (hp : CycleInterior p) (g : ℝ)
    (hg0 : p 2-p 0 < g) (hg1 : g < 1-(p 1-p 0)) :
    StochasticCycle g (1-(p 1-p 0)/(1-g)) (1-(p 2-p 0)/g) ∧
      cycleCF g (1-(p 1-p 0)/(1-g)) (1-(p 2-p 0)/g) = p := by
  rcases hp with ⟨hp0, hp1, hp2, hs⟩
  have hgpos : 0 < g := by linarith
  have hglt : g < 1 := by linarith
  have hden : 0 < 1-g := sub_pos.mpr hglt
  have ha0 : 0 < (p 1-p 0)/(1-g) := div_pos (sub_pos.mpr hp1) hden
  have hb0 : 0 < (p 2-p 0)/g := div_pos (sub_pos.mpr hp2) hgpos
  have ha1 : (p 1-p 0)/(1-g) < 1 := (div_lt_one hden).2 (by linarith)
  have hb1 : (p 2-p 0)/g < 1 := (div_lt_one hgpos).2 hg0
  constructor
  · exact ⟨hgpos, hglt, by linarith, by linarith, by linarith, by linarith⟩
  · have ha : (1-g)*(1-(1-(p 1-p 0)/(1-g))) = p 1-p 0 := by
      field_simp [hden.ne']
      ring
    have hb : g*(1-(1-(p 2-p 0)/g)) = p 2-p 0 := by
      field_simp [hgpos.ne']
      ring
    funext i
    fin_cases i <;> simp [cycleCF] <;> linarith

/-- Complete inheritance fibre, including every finite positive realization. -/
theorem cycle_fibre (p : Fin 3 → ℝ) (hp : CycleInterior p) (g x y : ℝ) :
    (StochasticCycle g x y ∧ cycleCF g x y = p) ↔
      (p 2-p 0 < g ∧ g < 1-(p 1-p 0) ∧
        x = 1-(p 1-p 0)/(1-g) ∧ y = 1-(p 2-p 0)/g) := by
  constructor
  · rintro ⟨hg, heq⟩
    rcases hg with ⟨hg0, hg1, hx0, hx1, hy0, hy1⟩
    have ha : p 1-p 0 = (1-g)*(1-x) := by
      rw [← heq]
      simp [cycleCF]
    have hb : p 2-p 0 = g*(1-y) := by
      rw [← heq]
      simp [cycleCF]
    have hden : 0 < 1-g := sub_pos.mpr hg1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hb]
      nlinarith [mul_pos hg0 hy0]
    · rw [ha]
      nlinarith [mul_pos hden hx0]
    · rw [ha]
      field_simp [hden.ne']
      ring
    · rw [hb]
      field_simp [hg0.ne']
      ring
  · rintro ⟨hg0, hg1, rfl, rfl⟩
    exact cycle_recover p hp g hg0 hg1

/-- Reconstruction of the known four-cycle wedge image. -/
theorem cycle_image (p : Fin 3 → ℝ) :
    CycleInterior p ↔ ∃ g x y, StochasticCycle g x y ∧ cycleCF g x y = p := by
  constructor
  · intro hp
    have hs := hp.2.2.2
    have h0 := hp.1
    let g := ((p 2-p 0) + (1-(p 1-p 0)))/2
    have hleft : p 2-p 0 < g := by dsimp [g]; linarith
    have hright : g < 1-(p 1-p 0) := by dsimp [g]; linarith
    exact ⟨g, 1-(p 1-p 0)/(1-g), 1-(p 2-p 0)/g,
      cycle_recover p hp g hleft hright⟩
  · rintro ⟨g, x, y, h, rfl⟩
    exact cycle_interior g x y h

theorem power_log_tangent (k : ℕ) (p q : ℝ)
    (hp : k ≠ 0 → 0 < p) (hq : k ≠ 0 → 0 < q) :
    Real.log (p^k) - Real.log (q^k) ≤ (k : ℝ)*(p/q-1) := by
  by_cases hk : k=0
  · simp [hk]
  · have h := Real.log_le_sub_one_of_pos (div_pos (hp hk) (hq hk))
    rw [Real.log_div (hp hk).ne' (hq hk).ne'] at h
    simpa [Real.log_pow, mul_sub] using
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k : (0 : ℝ) ≤ k)

/-- A finite-dimensional log-tangent certificate, with zero-count cells allowed. -/
theorem quartet_tangent (a b c : ℕ) (p q : Fin 3 → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hq0 : a ≠ 0 → 0 < q 0) (hq1 : b ≠ 0 → 0 < q 1)
    (hq2 : c ≠ 0 → 0 < q 2)
    (ht : (a : ℝ)*(p 0/q 0-1) + (b : ℝ)*(p 1/q 1-1) +
      (c : ℝ)*(p 2/q 2-1) ≤ 0) :
    quartetLikelihood (a,b,c) p ≤ quartetLikelihood (a,b,c) q := by
  have hnq : 0 ≤ quartetLikelihood (a,b,c) q := by
    unfold quartetLikelihood
    exact mul_nonneg (mul_nonneg (pow_nonneg (hq 0) _) (pow_nonneg (hq 1) _))
      (pow_nonneg (hq 2) _)
  by_cases hz0 : p 0=0 ∧ a ≠ 0
  · simpa [quartetLikelihood, hz0.1, zero_pow hz0.2] using hnq
  by_cases hz1 : p 1=0 ∧ b ≠ 0
  · simpa [quartetLikelihood, hz1.1, zero_pow hz1.2] using hnq
  by_cases hz2 : p 2=0 ∧ c ≠ 0
  · simpa [quartetLikelihood, hz2.1, zero_pow hz2.2] using hnq
  have hp0 : a ≠ 0 → 0 < p 0 := by
    intro h
    exact lt_of_le_of_ne (hp 0) (Ne.symm (fun e => hz0 ⟨e, h⟩))
  have hp1 : b ≠ 0 → 0 < p 1 := by
    intro h
    exact lt_of_le_of_ne (hp 1) (Ne.symm (fun e => hz1 ⟨e, h⟩))
  have hp2 : c ≠ 0 → 0 < p 2 := by
    intro h
    exact lt_of_le_of_ne (hp 2) (Ne.symm (fun e => hz2 ⟨e, h⟩))
  have pp (k : ℕ) (r : ℝ) (h : k ≠ 0 → 0 < r) : 0 < r^k := by
    by_cases hk : k=0
    · simp [hk]
    · exact pow_pos (h hk) k
  have hp0p := pp a (p 0) hp0
  have hp1p := pp b (p 1) hp1
  have hp2p := pp c (p 2) hp2
  have hq0p := pp a (q 0) hq0
  have hq1p := pp b (q 1) hq1
  have hq2p := pp c (q 2) hq2
  have ht0 := power_log_tangent a (p 0) (q 0) hp0 hq0
  have ht1 := power_log_tangent b (p 1) (q 1) hp1 hq1
  have ht2 := power_log_tangent c (p 2) (q 2) hp2 hq2
  unfold quartetLikelihood
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  linarith

theorem empirical_maximum (a b c : ℕ) (hz : a+b+c ≠ 0)
    (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : p 0+p 1+p 2=1) :
    quartetLikelihood (a,b,c) p ≤
      quartetLikelihood (a,b,c)
        ![(a : ℝ)/((a : ℝ)+b+c), (b : ℝ)/((a : ℝ)+b+c),
          (c : ℝ)/((a : ℝ)+b+c)] := by
  let n : ℝ := (a : ℝ)+b+c
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast Nat.pos_of_ne_zero hz
  have hq : ∀ i : Fin 3, 0 ≤ (![(a : ℝ)/n, (b : ℝ)/n, (c : ℝ)/n] i) := by
    intro i
    fin_cases i <;> dsimp <;> positivity
  have hpq (k : ℕ) (hk : k ≠ 0) : 0 < (k : ℝ)/n :=
    div_pos (by exact_mod_cast Nat.pos_of_ne_zero hk) hn
  have term (k : ℕ) (r : ℝ) (hr : 0 ≤ r) :
      (k : ℝ)*(r/((k : ℝ)/n)) ≤ n*r := by
    by_cases hk : k=0
    · simp only [hk, Nat.cast_zero, zero_mul]
      exact mul_nonneg hn.le hr
    · have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      have heq : (k : ℝ)*(r/((k : ℝ)/n)) = n*r := by
        field_simp [hkr, hn.ne']
      exact heq.le
  apply quartet_tangent a b c p _ hp hq (hpq a) (hpq b) (hpq c)
  change (a : ℝ)*(p 0/((a : ℝ)/n)-1) +
    (b : ℝ)*(p 1/((b : ℝ)/n)-1) + (c : ℝ)*(p 2/((c : ℝ)/n)-1) ≤ 0
  have hsum : n*(p 0+p 1+p 2)=n := by rw [hs, mul_one]
  have hnid : n = (a : ℝ)+b+c := rfl
  nlinarith [term a (p 0) (hp 0), term b (p 1) (hp 1), term c (p 2) (hp 2)]

theorem pair_pool_maximum (a b c : ℕ) (hab : b<a) (hc : a+b ≤ 2*c)
    (p : Fin 3 → ℝ) (hp : CycleWedge p) :
    quartetLikelihood (a,b,c) p ≤ quartetLikelihood (a,b,c)
      ![((a : ℝ)+b)/(2*((a : ℝ)+b+c)),
        ((a : ℝ)+b)/(2*((a : ℝ)+b+c)), (c : ℝ)/((a : ℝ)+b+c)] := by
  have had : 0 < a+b := by omega
  have hcn : 0 < c := by omega
  have hd : 0 < (a : ℝ)+b := by exact_mod_cast had
  have hcr : 0 < (c : ℝ) := by exact_mod_cast hcn
  have hn : 0 < (a : ℝ)+b+c := by positivity
  have hq0 : 0 < ((a : ℝ)+b)/(2*((a : ℝ)+b+c)) := by positivity
  have hq2 : 0 < (c : ℝ)/((a : ℝ)+b+c) := by positivity
  have hq : ∀ i : Fin 3, 0 ≤
      (![((a : ℝ)+b)/(2*((a : ℝ)+b+c)),
        ((a : ℝ)+b)/(2*((a : ℝ)+b+c)), (c : ℝ)/((a : ℝ)+b+c)] i) := by
    intro i
    fin_cases i <;> dsimp <;> positivity
  apply quartet_tangent a b c p _ hp.1 hq (fun _ => hq0) (fun _ => hq0) (fun _ => hq2)
  change (a : ℝ)*(p 0/(((a : ℝ)+b)/(2*((a : ℝ)+b+c)))-1) +
    (b : ℝ)*(p 1/(((a : ℝ)+b)/(2*((a : ℝ)+b+c)))-1) +
    (c : ℝ)*(p 2/((c : ℝ)/((a : ℝ)+b+c))-1) ≤ 0
  have hp2 : p 2=1-p 0-p 1 := by linarith [hp.2.1]
  have heq : (a : ℝ)*(p 0/(((a : ℝ)+b)/(2*((a : ℝ)+b+c)))-1) +
      (b : ℝ)*(p 1/(((a : ℝ)+b)/(2*((a : ℝ)+b+c)))-1) +
      (c : ℝ)*(p 2/((c : ℝ)/((a : ℝ)+b+c))-1) =
      ((a : ℝ)+b+c)*((a : ℝ)-b)*(p 0-p 1)/((a : ℝ)+b) := by
    rw [hp2]
    field_simp [hd.ne', hn.ne', hcr.ne']
    ring
  rw [heq]
  have habr : (b : ℝ) < a := by exact_mod_cast hab
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hn.le (by linarith))
      (sub_nonpos.mpr hp.2.2.1)) hd.le

theorem all_pool_maximum (a b c : ℕ) (hbc : b ≤ c) (hc : 2*c ≤ a+b)
    (p : Fin 3 → ℝ) (hp : CycleWedge p) :
    quartetLikelihood (a,b,c) p ≤ quartetLikelihood (a,b,c) ![1/3,1/3,1/3] := by
  apply quartet_tangent a b c p _ hp.1
    (by intro i; fin_cases i <;> norm_num)
    (by intro _; norm_num) (by intro _; norm_num) (by intro _; norm_num)
  change (a : ℝ)*(p 0/(1/3)-1) + (b : ℝ)*(p 1/(1/3)-1) +
    (c : ℝ)*(p 2/(1/3)-1) ≤ 0
  have hbcr : (b : ℝ) ≤ c := by exact_mod_cast hbc
  have hcr : (2 : ℝ)*c ≤ (a : ℝ)+b := by exact_mod_cast hc
  have h1 : (3*(b : ℝ)-((a : ℝ)+b+c))*(p 1-p 0) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hp.2.2.1)
  have h2 : (3*(c : ℝ)-((a : ℝ)+b+c))*(p 2-p 0) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hp.2.2.2)
  have hsum : ((a : ℝ)+b+c)*(p 0+p 1+p 2)=(a : ℝ)+b+c := by
    rw [hp.2.1, mul_one]
  norm_num
  nlinarith

/-- The three pooling cases always return a point of the closed network image. -/
theorem cycle_fit_feasible (a b c : ℕ) (hbc : b ≤ c) :
    CycleWedge (cycleFit a b c) := by
  by_cases hz : a+b+c=0
  · simp only [cycleFit, ite_eq_left hz]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    all_goals norm_num
  have hn : 0 < (a : ℝ)+b+c := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hbcr : (b : ℝ) ≤ c := by exact_mod_cast hbc
  by_cases hab : a ≤ b
  · have habr : (a : ℝ) ≤ b := by exact_mod_cast hab
    simp only [cycleFit, ite_eq_right hz, ite_eq_left hab]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> dsimp <;> positivity
    · dsimp
      field_simp [hn.ne']
    · exact div_le_div_of_nonneg_right habr hn.le
    · exact div_le_div_of_nonneg_right (habr.trans hbcr) hn.le
  by_cases hc : a+b ≤ 2*c
  · have hcr : (a : ℝ)+b ≤ 2*(c : ℝ) := by exact_mod_cast hc
    simp only [cycleFit, ite_eq_right hz, ite_eq_right hab, ite_eq_left hc]
    refine ⟨?_, ?_, le_rfl, ?_⟩
    · intro i; fin_cases i <;> dsimp <;> positivity
    · dsimp
      field_simp [hn.ne']
      ring
    · change ((a : ℝ)+b)/(2*((a : ℝ)+b+c)) ≤ (c : ℝ)/((a : ℝ)+b+c)
      apply (div_le_div_iff₀ (by positivity) hn).2
      nlinarith
  · simp only [cycleFit, ite_eq_right hz, ite_eq_right hab, ite_eq_right hc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    all_goals norm_num

/-- Exact maximum over the entire closed wedge, including all zero counts. -/
theorem cycle_fit_maximum (a b c : ℕ) (hbc : b ≤ c)
    (p : Fin 3 → ℝ) (hp : CycleWedge p) :
    quartetLikelihood (a,b,c) p ≤ cycleEnvelope a b c := by
  by_cases hz : a+b+c=0
  · have ha : a=0 := by omega
    have hb : b=0 := by omega
    have hc : c=0 := by omega
    simp [ha, hb, hc, quartetLikelihood, cycleEnvelope]
  by_cases hab : a ≤ b
  · simpa only [cycleEnvelope, cycleFit, ite_eq_right hz, ite_eq_left hab] using empirical_maximum a b c hz p hp.1 hp.2.1
  by_cases hc : a+b ≤ 2*c
  · simpa only [cycleEnvelope, cycleFit, ite_eq_right hz, ite_eq_right hab, ite_eq_left hc] using
      pair_pool_maximum a b c (by omega) hc p hp
  · simpa only [cycleEnvelope, cycleFit, ite_eq_right hz, ite_eq_right hab, ite_eq_right hc] using
      all_pool_maximum a b c hbc (by omega) p hp

theorem cycleEnvelope_positive (a b c : ℕ) (hbc : b ≤ c) :
    0 < cycleEnvelope a b c := by
  have hu : CycleWedge ![(1/3 : ℝ),1/3,1/3] := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num
    all_goals norm_num
  have h := cycle_fit_maximum a b c hbc _ hu
  have hp : 0 < quartetLikelihood (a,b,c) ![(1/3 : ℝ),1/3,1/3] := by
    unfold quartetLikelihood
    dsimp
    positivity
  exact hp.trans_le h

theorem cycle_perturb_interior (p : Fin 3 → ℝ) (hp : CycleWedge p)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    CycleInterior (cyclePerturb p t) := by
  have h0 := mul_nonneg (sub_nonneg.mpr ht1) (hp.1 0)
  have h1 := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hp.2.2.1)
  have h2 := mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hp.2.2.2)
  have hs : (1-t)*(p 0+p 1+p 2)=1-t := by rw [hp.2.1, mul_one]
  unfold CycleInterior cyclePerturb
  dsimp
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  · nlinarith

/-- Every likelihood upper bound on positive finite parameters extends to the closure. -/
theorem cycle_bound_closure (counts : Counts) (p : Fin 3 → ℝ) (hp : CycleWedge p)
    (u : ℝ) (hu : ∀ g x y, StochasticCycle g x y →
      quartetLikelihood counts (cycleCF g x y) ≤ u) :
    quartetLikelihood counts p ≤ u := by
  have hcont : Continuous (fun t : ℝ => quartetLikelihood counts (cyclePerturb p t)) := by
    unfold quartetLikelihood cyclePerturb
    fun_prop
  have hlim : Filter.Tendsto (fun t : ℝ => quartetLikelihood counts (cyclePerturb p t))
      (𝓝[>] (0 : ℝ)) (𝓝 (quartetLikelihood counts (cyclePerturb p 0))) :=
    hcont.continuousAt.continuousWithinAt
  have hpzero : cyclePerturb p 0 = p := by ext i; simp [cyclePerturb]
  rw [hpzero] at hlim
  apply le_of_tendsto hlim
  have ht0 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have ht1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [ht0, ht1] with t ht0 ht1
  obtain ⟨g, x, y, hpar, heq⟩ :=
    (cycle_image (cyclePerturb p t)).1 (cycle_perturb_interior p hp t ht0 ht1.le)
  rw [← heq]
  exact hu g x y hpar

/-- Complete continuous-profile certificate; the maximum may be attained only at a limit. -/
theorem cycle_supremum (a b c : ℕ) (hbc : b ≤ c) :
    IsLUB {v : ℝ | ∃ g x y, StochasticCycle g x y ∧
      v = quartetLikelihood (a,b,c) (cycleCF g x y)} (cycleEnvelope a b c) := by
  constructor
  · rintro v ⟨g, x, y, hpar, rfl⟩
    exact cycle_fit_maximum a b c hbc _
      (cycle_interior_wedge _ (cycle_interior g x y hpar))
  · intro u hu
    exact cycle_bound_closure (a,b,c) (cycleFit a b c) (cycle_fit_feasible a b c hbc) u
      (fun g x y hpar => hu ⟨g, x, y, hpar, rfl⟩)

/-- Varying the nondisplayed category covers the full closed CF simplex. -/
theorem cycle_order_union (p : Fin 3 → ℝ) :
    (p 0 ≤ p 1 ∧ p 0 ≤ p 2) ∨ (p 1 ≤ p 0 ∧ p 1 ≤ p 2) ∨
      (p 2 ≤ p 0 ∧ p 2 ≤ p 1) := by
  by_cases h01 : p 0 ≤ p 1
  · by_cases h02 : p 0 ≤ p 2
    · exact Or.inl ⟨h01, h02⟩
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)
  · by_cases h12 : p 1 ≤ p 2
    · exact Or.inr (Or.inl ⟨by linarith, h12⟩)
    · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

end NetworkFit
