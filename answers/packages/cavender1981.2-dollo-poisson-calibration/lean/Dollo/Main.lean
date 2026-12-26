module
public import Dollo.Defs
public noncomputable section
namespace Dollo
open Filter Set
open scoped BigOperators Topology

theorem lattice_gap (M r n : ℕ) (hr : 3*r < M) (hn : M < n) :
    mean M/(n+1:ℝ) < 1/3 ∧ (1:ℝ)/3 ≤ mean M-r := by
  have hn' : (M:ℝ) < n := by exact_mod_cast hn
  have hr' : (3:ℝ)*r+1 ≤ M := by exact_mod_cast (show 3*r+1 ≤ M by omega)
  unfold mean
  constructor
  · apply (div_lt_iff₀ (by positivity)).mpr; linarith
  · linarith

theorem one_coin_identity (p q A B : ℝ) :
    slope p q 1 A B = (p-q)*(A-B) := by unfold slope; ring

private theorem mass_add_trial (n r : ℕ) (p : ℝ) :
    mass (n + 1) r p = (1 - p) * mass n r p + p * prev n r p := by
  obtain _ | r := r
  · simp [mass, prev, pow_succ, mul_comm]
  · by_cases h : r + 1 ≤ n
    · have h₁ : n + 1 - (r + 1) = n - r := by omega
      have h₂ : n - r = n - (r + 1) + 1 := by omega
      rw [show prev n (r + 1) p = mass n r p by simp [prev]]
      simp only [mass, h₁, Nat.choose_succ_succ, Nat.cast_add]
      rw [h₂, pow_succ (1 - p) (n - (r + 1)), pow_succ p r]
      ring
    · by_cases h' : r = n
      · subst r
        simp [mass, prev, pow_succ, mul_comm]
      · have hn : n < r := by omega
        simp [mass, prev, Nat.choose_eq_zero_of_lt hn,
          Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hn),
          Nat.choose_eq_zero_of_lt (show n < r + 1 by omega)]

private theorem cdf_add_threshold (n r : ℕ) (p : ℝ) :
    cdf n (r + 1) p = cdf n r p + mass n (r + 1) p := by
  simp only [cdf, Finset.sum_range_succ]

private theorem cdf_add_trial (n r : ℕ) (p : ℝ) :
    cdf (n + 1) r p = cdf n r p - p * mass n r p := by
  induction r with
  | zero =>
    simp [cdf, mass_add_trial, prev]
    ring
  | succ r ih =>
    rw [cdf_add_threshold, cdf_add_threshold n, mass_add_trial, ih,
      show prev n (r + 1) p = mass n r p by simp [prev]]
    ring

private theorem hasDerivAt_mass_of_cdf (n r : ℕ) (p : ℝ)
    (h : ∀ i, HasDerivAt (cdf (n + 1) i) (-(n + 1 : ℝ) * mass n i p) p) :
    HasDerivAt (mass (n + 1) r) ((n + 1 : ℝ) * (prev n r p - mass n r p)) p := by
  cases r with
  | zero =>
    have eq : cdf (n + 1) 0 = mass (n + 1) 0 := by
      funext x
      simp [cdf]
    rw [← eq]
    convert h 0 using 1
    simp [prev]
    ring
  | succ r =>
    have same : (fun x => cdf (n + 1) (r + 1) x - cdf (n + 1) r x) =
        mass (n + 1) (r + 1) := by
      funext x
      rw [cdf_add_threshold]
      ring
    rw [← same]
    convert (h (r + 1)).sub (h r) using 1
    simp only [show prev n (r + 1) p = mass n r p by simp [prev]]
    ring

private theorem hasDerivAt_cdf (n r : ℕ) (p : ℝ) :
    HasDerivAt (cdf (n + 1) r) (-(n + 1 : ℝ) * mass n r p) p := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero =>
      have same : cdf 1 0 = (fun x => 1 - x) := by
        funext x
        simp [cdf, mass]
      rw [same]
      simpa [mass, Pi.sub_def, id] using (hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)
    | succ r =>
      have h : cdf 1 (r + 1) = fun _ => 1 := by
        funext x
        unfold cdf
        rw [← Finset.sum_subset (Finset.range_mono (show 2 ≤ r + 1 + 1 by omega))
          (fun k _ hk => by
            rw [Finset.mem_range, not_lt] at hk
            simp [mass, Nat.choose_eq_zero_of_lt (show 1 < k by omega)])]
        simp [Finset.sum_range_succ, mass]
      rw [h]
      simpa [mass, Nat.choose_eq_zero_of_lt (Nat.succ_pos r)] using hasDerivAt_const p (1 : ℝ)
  | succ n ih =>
    have massDeriv := hasDerivAt_mass_of_cdf n r p ih
    rw [show cdf (n + 1 + 1) r = (fun x => cdf (n + 1) r x - x * mass (n + 1) r x) from
      funext (cdf_add_trial (n + 1) r)]
    convert! (ih r).sub ((hasDerivAt_id p).mul massDeriv) using 1
    change -(↑(n + 1) + 1) * mass (n + 1) r p =
      -(↑n + 1) * mass n r p -
        (1 * mass (n + 1) r p + p * ((↑n + 1) * (prev n r p - mass n r p)))
    rw [mass_add_trial, Nat.cast_succ]
    ring

private theorem hasDerivAt_blend (n r : ℕ) (hn : n > 0) (p₀ c q : ℝ) :
    let p := pLine n p₀ c q
    HasDerivAt (blend n r p₀ c) (slope p q c (mass (n - 1) r p) (prev (n - 1) r p)) q := by
  obtain _ | n := n
  · omega
  let p := pLine (n + 1) p₀ c q
  have pDeriv : HasDerivAt (pLine (n + 1) p₀ c) (-c / (n + 1 : ℝ)) q := by
    convert (hasDerivAt_const q p₀).sub (((hasDerivAt_id q).const_mul c).div_const (n + 1 : ℝ))
      using 1
    · funext x
      simp [pLine, id, Nat.cast_succ]
    · ring
  have massDeriv := hasDerivAt_mass_of_cdf n r p (fun i => hasDerivAt_cdf n i p)
  change HasDerivAt (fun x => cdf (n + 1) r (pLine (n + 1) p₀ c x) -
    x * mass (n + 1) r (pLine (n + 1) p₀ c x)) (slope p q c (mass n r p) (prev n r p)) q
  convert! ((hasDerivAt_cdf n r p).comp q pDeriv).sub
    ((hasDerivAt_id q).mul (massDeriv.comp q pDeriv)) using 1
  change slope p q c (mass n r p) (prev n r p) =
    -(n + 1 : ℝ) * mass n r p * (-c / (n + 1 : ℝ)) -
      (1 * mass (n + 1) r p + q * ((n + 1 : ℝ) * (prev n r p - mass n r p) * (-c / (n + 1 : ℝ))))
  rw [mass_add_trial]
  unfold slope
  field_simp
  ring

theorem general_derivative (n r : ℕ) (hn : n > 0) (p₀ c q : ℝ) :
    let p := pLine n p₀ c q
    HasDerivAt (blend n r p₀ c)
      (slope p q c (mass (n-1) r p) (prev (n-1) r p)) q := by
  exact hasDerivAt_blend n r hn p₀ c q

private theorem mass_prev_times (n r : ℕ) (p : ℝ) :
    prev n r p * ((n + 1 : ℝ) * p) = r * mass (n + 1) r p := by
  cases r with
  | zero => simp [prev]
  | succ r =>
    rw [show prev n (r + 1) p = mass n r p by simp [prev]]
    have h : (n + 1 : ℝ) * n.choose r = (n + 1).choose (r + 1) * (r + 1 : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n r
    simp only [mass, Nat.add_sub_add_right, Nat.cast_succ, pow_succ p r]
    linear_combination (p ^ r * p * (1 - p) ^ (n - r)) * h

private theorem mass_current_times (n r : ℕ) (p : ℝ) (hr : r ≤ n + 1) :
    mass n r p * ((n + 1 : ℝ) * (1 - p)) = ((n + 1 : ℝ) - r) * mass (n + 1) r p := by
  have h : (n.choose r : ℝ) * (n + 1 : ℝ) = (n + 1).choose r * ((n + 1 : ℝ) - r) := by
    exact_mod_cast Nat.choose_mul_succ_eq n r
  by_cases hrn : r ≤ n
  · have h₁ : n + 1 - r = n - r + 1 := by omega
    simp only [mass, h₁, pow_succ (1 - p) (n - r)]
    linear_combination (p ^ r * (1 - p) ^ (n - r) * (1 - p)) * h
  · have eq : r = n + 1 := by omega
    subst r
    simp [mass]

theorem fixed_derivative (M r n : ℕ) (hn : n > 0) (hr : r ≤ n) (q : ℝ)
    (hp : 0 < pLine n (mean M/n) 1 q) (hp1 : pLine n (mean M/n) 1 q < 1) :
    let p := pLine n (mean M/n) 1 q
    deriv (blend n r (mean M/n) 1) q = (p-q)*mass n r p*(mean M-q-r)/(n*p*(1-p)) := by
  have hd := (general_derivative n r hn (mean M/n) 1 q).deriv
  rw [hd,one_coin_identity]
  obtain _ | n := n
  · omega
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] at hp hp1 ⊢
  let p := pLine (n + 1) (mean M / (n + 1 : ℝ)) 1 q
  have nd : (n + 1 : ℝ) ≠ 0 := by positivity
  have np : p ≠ 0 := ne_of_gt hp
  have n1p : 1 - p ≠ 0 := by exact ne_of_gt (sub_pos.mpr hp1)
  change (p - q) * (mass n r p - prev n r p) =
    (p - q) * mass (n + 1) r p * (mean M - q - r) / ((n + 1 : ℝ) * p * (1 - p))
  have hcurr : mass n r p = ((n + 1 : ℝ) - r) * mass (n + 1) r p / ((n + 1 : ℝ) * (1 - p)) :=
    (eq_div_iff (mul_ne_zero nd n1p)).mpr (mass_current_times n r p hr)
  have hprev : prev n r p = r * mass (n + 1) r p / ((n + 1 : ℝ) * p) :=
    (eq_div_iff (mul_ne_zero nd np)).mpr (mass_prev_times n r p)
  have pn : (n + 1 : ℝ) * p = mean M - q := by
    dsimp [p, pLine]
    push_cast
    field_simp
  rw [hcurr, hprev, ← pn]
  field_simp
  ring

theorem derivative_sign (p q b n lam r : ℝ) (hpq : q < p) (hb : 0 < b)
    (hn : 0 < n) (hp : 0 < p) (hp1 : p < 1) :
    (0 < (p-q)*b*(lam-q-r)/(n*p*(1-p)) ↔ r < lam-q) ∧
    ((p-q)*b*(lam-q-r)/(n*p*(1-p)) < 0 ↔ lam-q < r) := by
  have hd : 0 < n*p*(1-p) := by positivity
  have ht : 0 < (p-q)*b := mul_pos (sub_pos.mpr hpq) hb
  constructor
  · rw [lt_div_iff₀ hd, zero_mul, mul_pos_iff_of_pos_left ht, sub_pos]
  · rw [div_lt_iff₀ hd, zero_mul]
    simpa only [mul_zero, sub_neg] using
      (mul_lt_mul_iff_right₀ ht : (p - q) * b * (lam - q - r) < (p - q) * b * 0 ↔
        lam - q - r < 0)

theorem interpolation_endpoints (n r : ℕ) (_hn : 0 < n) (p₀ c h : ℝ)
    (hh : pLine n p₀ c h = h) :
    blend n r p₀ c 0 = cdf n r p₀ ∧ blend n r p₀ c h = cdf (n+1) r h := by
  constructor
  · simp [blend,pLine]
  · simp only [blend,hh]
    exact (cdf_add_trial n r h).symm

theorem cdf_at_or_after (n r : ℕ) (p : ℝ) (h : n ≤ r) : cdf n r p = 1 := by
  unfold cdf
  have eq : (∑ k ∈ Finset.range (n+1), mass n k p) = ∑ k ∈ Finset.range (r+1), mass n k p := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    simp only [Finset.mem_range,not_lt] at hk
    simp [mass,Nat.choose_eq_zero_of_lt (by omega : n < k)]
  rw [←eq]
  have e := (add_pow p (1-p) n).symm
  rw [show p+(1-p) = 1 by ring,one_pow] at e
  simpa [mass,mul_comm,mul_assoc,mul_left_comm] using e

theorem adjacent_order (M r n : ℕ) (hM : 0 < M) (hn : M < n) :
    (3*r < M → fixed M r n < fixed M r (n+1)) ∧
    (M ≤ 3*r → fixed M r (n+1) ≤ fixed M r n) ∧
    (M ≤ 3*r → r ≤ n → fixed M r (n+1) < fixed M r n) := by
  let h := mean M/(n+1:ℝ)
  let g := blend n r (mean M/n) 1
  have n0 : 0 < n := by omega
  have nd : 0 < (n:ℝ) := by exact_mod_cast n0
  have hm : 0 < mean M := by unfold mean; positivity
  have h0 : 0 < h := div_pos hm (by positivity)
  have hn' : (M:ℝ) < n := by exact_mod_cast hn
  have hmean : mean M < (n:ℝ) := by unfold mean; linarith
  have endp : pLine n (mean M/n) 1 h = h := by
    dsimp [pLine,h]; field_simp; ring
  obtain ⟨start,finish⟩ := interpolation_endpoints n r n0 (mean M/n) 1 h endp
  have cont : ContinuousOn g (Icc 0 h) := by
    unfold g blend pLine cdf mass
    fun_prop
  have getSign (hrn : r ≤ n) (q : ℝ) (hq : q∈Ioo 0 h) :
      (0 < deriv g q ↔ (r:ℝ) < mean M-q) ∧ (deriv g q < 0 ↔ mean M-q < r) := by
    let p := pLine n (mean M/n) 1 q
    have qh : q*(n+1:ℝ) < mean M := (lt_div_iff₀ (by positivity)).mp hq.2
    have pq : q < p := by
      dsimp [p,pLine]
      rw [one_mul,←sub_div,lt_div_iff₀ nd]; linarith
    have pp : 0 < p := hq.1.trans pq
    have p1 : p < 1 := by
      dsimp [p,pLine]
      rw [one_mul,←sub_div,div_lt_iff₀ nd]; linarith [hq.1]
    have mb : 0 < mass n r p := by
      exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hrn) (pow_pos pp _))
        (pow_pos (sub_pos.mpr p1) _)
    dsimp only [g]
    rw [fixed_derivative M r n n0 hrn q pp p1]
    exact derivative_sign p q (mass n r p) n (mean M) r pq mb nd pp p1
  have left : 0∈Icc (0:ℝ) h := ⟨le_rfl,h0.le⟩
  have right : h∈Icc (0:ℝ) h := ⟨h0.le,le_rfl⟩
  have down (high : M ≤ 3*r) (hrn : r ≤ n) : fixed M r (n+1) < fixed M r n := by
    have dec := strictAntiOn_of_deriv_neg (convex_Icc 0 h) cont (fun q hq => by
      rw [interior_Icc] at hq
      apply (getSign hrn q hq).2.mpr
      have : (M:ℝ) ≤ 3*r := by exact_mod_cast high
      unfold mean; linarith [hq.1])
    have v := dec left right h0
    dsimp only [g] at v
    rw [start,finish] at v
    simpa [fixed,h] using v
  refine ⟨?_,?_,down⟩
  · intro low
    have rn : r ≤ n := by omega
    have inc := strictMonoOn_of_deriv_pos (convex_Icc 0 h) cont (fun q hq => by
      rw [interior_Icc] at hq
      apply (getSign rn q hq).1.mpr
      obtain ⟨small,gap⟩ := lattice_gap M r n low hn
      have iq : q < mean M/(n+1:ℝ) := hq.2
      linarith)
    have v := inc left right h0
    dsimp only [g] at v
    rw [start,finish] at v
    simpa [fixed,h] using v
  · intro high
    by_cases rn : r ≤ n
    · exact (down high rn).le
    · have a : n ≤ r := by omega
      have b : n+1 ≤ r := by omega
      unfold fixed
      rw [cdf_at_or_after _ _ _ a,cdf_at_or_after _ _ _ b]


theorem poisson_limit (M r : ℕ) :
    Tendsto (fixed M r) atTop (𝓝 (pois M r)) := by
  have h : Tendsto (fun n : ℕ => (n : ℝ) * (mean M / n)) atTop (𝓝 (mean M)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have nz : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  exact tendsto_finsetSum _ fun k _ =>
    ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop k h

theorem tail_exact (M r L : ℕ) (hM : 0 < M) (hL : M < L) :
    (3*r < M → IsLeast (tailSet M r L) (fixed M r L) ∧ fixed M r L < pois M r) ∧
    (M ≤ 3*r → IsGLB (tailSet M r L) (pois M r) ∧ ∀ n, L ≤ n → pois M r < fixed M r n) := by
  let f := fun j : ℕ => fixed M r (j+L)
  have lim : Tendsto f atTop (𝓝 (pois M r)) :=
    (poisson_limit M r).comp (tendsto_add_atTop_nat L)
  constructor
  · intro hr
    have sm : StrictMono f := strictMono_nat_of_lt_succ fun j => by
      simpa [f,Nat.succ_add] using (adjacent_order M r (j+L) hM (by omega)).1 hr
    refine ⟨⟨⟨0,by simp⟩,?_⟩,?_⟩
    · rintro _ ⟨j,rfl⟩; simpa [f] using sm.monotone (Nat.zero_le j)
    · have h1 : f 1 ≤ pois M r :=
        ge_of_tendsto lim (eventually_atTop.2 ⟨1,fun j hj => sm.monotone hj⟩)
      simpa [f] using (sm (by decide : 0 < 1)).trans_le h1
  · intro hr
    have mono : Antitone f := antitone_nat_of_succ_le fun j => by
      simpa [f,Nat.succ_add] using (adjacent_order M r (j+L) hM (by omega)).2.1 hr
    have lower (j : ℕ) : pois M r ≤ f j :=
      le_of_tendsto lim (eventually_atTop.2 ⟨j,fun k hk => mono hk⟩)
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro _ ⟨j,rfl⟩; exact lower j
    · intro b hb; exact ge_of_tendsto' lim (fun j => hb ⟨j,rfl⟩)
    · intro n hn
      let j := max r n
      have hj : n ≤ j := le_max_right _ _
      have hs := (adjacent_order M r j hM (by omega)).2.2 hr (le_max_left _ _)
      have hleft : pois M r ≤ fixed M r (j+1) := by
        simpa [f,Nat.sub_add_cancel (show L ≤ j+1 by omega)] using lower (j+1-L)
      have hright : fixed M r j ≤ fixed M r n := by
        simpa [f,Nat.sub_add_cancel (show L ≤ j by omega),Nat.sub_add_cancel hn] using
          mono (show n-L ≤ j-L by omega)
      exact hleft.trans_lt (hs.trans_le hright)

theorem full_after_observed (M : ℕ) (hM : 0 < M) : M < firstFull M := by
  unfold firstFull; omega

theorem cap_coefficients (m δ : ℝ) (hm : 0 < m) (hd : (1:ℝ)/3 ≤ δ) (hd1 : δ < 1) :
    0 < m*(1-δ)/(m+δ) ∧ m*(1-δ)/(m+δ) < 2/3 := by
  have den : 0 < m+δ := by linarith
  refine ⟨div_pos (mul_pos hm (sub_pos.mpr hd1)) den, (div_lt_iff₀ den).mpr ?_⟩
  nlinarith [mul_nonneg hm.le (sub_nonneg.mpr hd)]

theorem cap_slope (p q c A B : ℝ) (hp : p ≤ 1/4) (hq : 0 ≤ q) (hpq : q ≤ p)
    (hc : 0 ≤ c) (hc1 : c < 2/3) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    slope p q c A B ≤ 0 := by
  have ha : c*(1-q)-(1-p) ≤ 0 := by nlinarith [mul_nonneg hc hq]
  have hb : c*q-p ≤ 0 := by nlinarith [mul_nonneg (show 0 ≤ 1-c by linarith) hq]
  exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hA) (mul_nonpos_of_nonpos_of_nonneg hb hB)

theorem capped_cell (M r : ℕ) (hM : 0 < M) (hmod : M%3 ≠ 0) :
    let m := 4*M/3
    fixed M r (m+1) ≤ cdf m r (1/4) ∧ (r ≤ m → fixed M r (m+1) < cdf m r (1/4)) := by
  dsimp only
  let m := 4 * M / 3
  let delta := 4 * mean M - m
  have hm : 0 < m := by dsimp [m]; omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hrem : (4 * M) % 3 = M % 3 := by omega
  have e : (4 * (M : ℝ)) = 3 * m + ((4 * M) % 3 : ℕ) := by
    exact_mod_cast (show 4 * M = 3 * m + (4 * M) % 3 by
      dsimp [m]
      omega)
  have hdelta : (1 : ℝ) / 3 ≤ delta := by
    have hnat : 1 ≤ (4 * M) % 3 := by omega
    have hr : (1 : ℝ) ≤ ((4 * M) % 3 : ℕ) := by exact_mod_cast hnat
    unfold delta mean
    linarith
  have hdelta' : delta < 1 := by
    have hnat : (4 * M) % 3 < 3 := by omega
    have hr : (((4 * M) % 3 : ℕ) : ℝ) < 3 := by exact_mod_cast hnat
    unfold delta mean
    linarith
  let h := mean M / (m + 1 : ℝ)
  let c := m * (1 - delta) / (m + delta)
  have hc := cap_coefficients (m : ℝ) delta hm' hdelta hdelta'
  have hp0 : 0 < h := by
    have : (0 : ℝ) < M := by exact_mod_cast hM
    unfold h mean
    positivity
  have hp1 : h < 1 / 4 := by
    unfold h
    apply (div_lt_iff₀ (by positivity)).mpr
    unfold delta at hdelta'
    linarith
  have hc_eq : pLine m (1 / 4) c h = h := by
    have hden : (m : ℝ) + delta = 4 * mean M := by unfold delta; ring
    have hM0 : 0 < mean M := by unfold mean; positivity
    unfold pLine h c
    rw [hden]
    have he : 4 * mean M = (m : ℝ) + delta := hden.symm
    field_simp
    linarith only [he]
  obtain ⟨start, finish⟩ := interpolation_endpoints m r hm (1 / 4) c h hc_eq
  by_cases hrn : r ≤ m
  · let f := blend m r (1 / 4) c
    have cont : ContinuousOn f (Icc (0 : ℝ) h) := by
      unfold f blend pLine cdf mass
      fun_prop
    have down : StrictAntiOn f (Icc (0 : ℝ) h) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 h) cont
      intro q hq
      rw [interior_Icc] at hq
      let p := pLine m (1 / 4) c q
      have hden : (0 : ℝ) < c / m := div_pos hc.1 hm'
      have hrel : p = h + (c / m) * (h - q) := by
        unfold pLine at hc_eq
        unfold p pLine
        linear_combination (norm := ring) hc_eq
      have hp : p ≤ 1 / 4 := by
        unfold p pLine
        exact sub_le_self _ (div_nonneg (mul_nonneg hc.1.le hq.1.le) hm'.le)
      have hqp : q < p := by
        rw [hrel]
        exact hq.2.trans_le (le_add_of_nonneg_right (mul_nonneg hden.le (sub_nonneg.mpr hq.2.le)))
      have hpos : 0 < p := hq.1.trans hqp
      have hmass : 0 < mass m r p := by
        unfold mass
        exact mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hrn) (pow_pos hpos _))
          (pow_pos (by linarith) _)
      have hmass_nonneg (k i : ℕ) : 0 ≤ mass k i p := by
        unfold mass
        exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hpos.le _))
          (pow_nonneg (by linarith) _)
      have hA := hmass_nonneg (m - 1) r
      have hB : 0 ≤ prev (m - 1) r p := by
        unfold prev
        split
        · exact le_rfl
        · exact hmass_nonneg _ _
      have hsum : 0 < mass (m - 1) r p ∨ 0 < prev (m - 1) r p := by
        by_contra hfalse
        push Not at hfalse
        have Ae : mass (m - 1) r p = 0 := le_antisymm hfalse.1 hA
        have Be : prev (m - 1) r p = 0 := le_antisymm hfalse.2 hB
        have he : m = (m - 1) + 1 := by omega
        have massRec := mass_add_trial (m - 1) r p
        rw [← he, Ae, Be, mul_zero, mul_zero, add_zero] at massRec
        exact (ne_of_gt hmass) massRec
      have ha : c * (1 - q) - (1 - p) < 0 := by
        nlinarith [mul_nonneg hc.1.le hq.1.le]
      have hb : c * q - p < 0 := by
        nlinarith [mul_nonneg (show 0 ≤ 1 - c by linarith [hc.2]) hq.1.le]
      change deriv (blend m r (1 / 4) c) q < 0
      rw [(general_derivative m r hm (1 / 4) c q).deriv]
      change slope p q c (mass (m - 1) r p) (prev (m - 1) r p) < 0
      unfold slope
      rcases hsum with hA' | hB'
      · exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos ha hA') (mul_nonpos_of_nonpos_of_nonneg hb.le hB)
      · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonpos_of_nonneg ha.le hA) (mul_neg_of_neg_of_pos hb hB')
    have strict := down (show (0 : ℝ) ∈ Icc 0 h from ⟨le_rfl, hp0.le⟩)
      (show h ∈ Icc (0 : ℝ) h from ⟨hp0.le, le_rfl⟩) hp0
    change blend m r (1 / 4) c h < blend m r (1 / 4) c 0 at strict
    rw [start, finish] at strict
    have bound : fixed M r (m + 1) < cdf m r (1 / 4) := by
      simpa only [fixed, Nat.cast_add, Nat.cast_one, h] using strict
    exact ⟨bound.le, fun _ => bound⟩
  · have lo : m ≤ r := by omega
    have hi : m + 1 ≤ r := by omega
    change fixed M r (m + 1) ≤ cdf m r (1 / 4) ∧ (r ≤ m → fixed M r (m + 1) < cdf m r (1 / 4))
    unfold fixed
    rw [cdf_at_or_after _ _ _ lo, cdf_at_or_after _ _ _ hi]
    exact ⟨le_rfl, fun impossible => (hrn impossible).elim⟩

private theorem cdf_antitone (n r : ℕ) :
    AntitoneOn (cdf n r) (Icc (0 : ℝ) 1) := by
  cases n with
  | zero =>
    intro a ha b hb hab
    rw [cdf_at_or_after _ _ _ (Nat.zero_le _), cdf_at_or_after _ _ _ (Nat.zero_le _)]
  | succ n =>
    have cont : ContinuousOn (cdf (n + 1) r) (Icc (0 : ℝ) 1) := by
      unfold cdf mass
      fun_prop
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1) cont
    · intro p _
      exact (hasDerivAt_cdf n r p).differentiableAt.differentiableWithinAt
    · intro p hp
      rw [interior_Icc] at hp
      rw [(hasDerivAt_cdf n r p).deriv]
      have hm : 0 ≤ mass n r p := by
        unfold mass
        exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hp.1.le _))
          (pow_nonneg (sub_nonneg.mpr hp.2.le) _)
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hm

private theorem enough_trials (M n : ℕ) :
    firstFull M ≤ n ↔ 4 * M ≤ 3 * n := by
  unfold firstFull
  omega

theorem floor_dominance (M r : ℕ) (hM : 0 < M) :
    tailSet M r (firstFull M) ⊆ floorSet M r ∧
    ∀ z∈floorSet M r, ∃ w∈tailSet M r (firstFull M), w ≤ z := by
  have hmean : 0 < mean M := by
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    unfold mean
    positivity
  have feasible (n : ℕ) (hn : firstFull M ≤ n) :
      0 < mean M / (n : ℝ) ∧ mean M / n ≤ 1 / 4 ∧
       ⌊mean M / (mean M / (n : ℝ))⌋₊ = n := by
    have nd : (0 : ℝ) < n := by exact_mod_cast ((full_after_observed M hM).trans_le hn).trans_le' (Nat.zero_le _)
    have enough : (4 : ℝ) * M ≤ 3 * n := by exact_mod_cast (enough_trials M n).mp hn
    have bound : mean M / (n : ℝ) ≤ 1 / 4 := by
      apply (div_le_iff₀ nd).mpr
      unfold mean
      linarith
    refine ⟨div_pos hmean nd, bound, ?_⟩
    rw [show mean M / (mean M / (n : ℝ)) = n from by field_simp, Nat.floor_natCast]
  constructor
  · rintro _ ⟨j, rfl⟩
    let n := j + firstFull M
    have hn : firstFull M ≤ n := by unfold n; omega
    obtain ⟨pos, bound, ht⟩ := feasible n hn
    refine ⟨mean M / n, pos, bound, ?_⟩
    change fixed M r n = cdf ⌊mean M / (mean M / (n : ℝ))⌋₊ r (mean M / n)
    rw [ht]
    rfl
  · rintro _ ⟨sigma, hs, hs1, rfl⟩
    let n := ⌊mean M / sigma⌋₊
    let m := 4 * M / 3
    have lhs : (m : ℝ) ≤ 4 * mean M := by
      have m_nat : 3 * m ≤ 4 * M := by unfold m; omega
      have m_real : 3 * (m : ℝ) ≤ 4 * M := by exact_mod_cast m_nat
      unfold mean
      linarith
    have hmin : m ≤ n := by
      apply Nat.le_floor
      apply (le_div_iff₀ hs).mpr
      have mh : (0 : ℝ) ≤ m := by positivity
      nlinarith [mul_nonneg mh (show 0 ≤ (1 : ℝ) / 4 - sigma by linarith)]
    have hn : (0 : ℝ) < n := by
      have : 0 < n := lt_of_lt_of_le (by unfold m; omega) hmin
      exact_mod_cast this
    have hsMem : sigma ∈ Icc (0 : ℝ) 1 := ⟨hs.le, by linarith⟩
    by_cases full : firstFull M ≤ n
    · obtain ⟨pos, bound, _⟩ := feasible n full
      have hcell : (n : ℝ) ≤ mean M / sigma := Nat.floor_le (by positivity)
      have hsig : sigma ≤ mean M / n := by
        apply (le_div_iff₀ hn).mpr
        simpa [mul_comm] using (le_div_iff₀ hs).mp hcell
      refine ⟨fixed M r n, ⟨n - firstFull M, by
        change fixed M r (n - firstFull M + firstFull M) = fixed M r n
        rw [Nat.sub_add_cancel full]⟩, ?_⟩
      have hmem : mean M / (n : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨pos.le, by linarith⟩
      exact cdf_antitone n r hsMem hmem hsig
    · have he : firstFull M = m + 1 ∧ n = m ∧ M % 3 ≠ 0 := by
        unfold firstFull m at *
        omega
      have cap := (capped_cell M r hM he.2.2).1
      have bound : cdf m r (1 / 4) ≤ cdf m r sigma :=
        cdf_antitone m r hsMem (by norm_num) hs1
      refine ⟨fixed M r (m + 1), ⟨0, by simp [he.1]⟩, ?_⟩
      change fixed M r (m + 1) ≤ cdf n r sigma
      rw [he.2.1]
      exact cap.trans bound

theorem floor_lower_equiv (M r : ℕ) (hM : 0 < M) :
    lowerBounds (floorSet M r) = lowerBounds (tailSet M r (firstFull M)) ∧
    fixed M r (firstFull M) ∈ floorSet M r := by
  obtain ⟨incl,dom⟩ := floor_dominance M r hM
  refine ⟨Set.ext fun b => ⟨fun hb z hz => hb (incl hz),?_⟩,incl ⟨0,by simp⟩⟩
  intro hb z hz
  obtain ⟨w,hw,hz'⟩ := dom z hz
  exact (hb hw).trans hz'

theorem floor_nonattainment (M r : ℕ) (hM : 0 < M) (high : M ≤ 3*r) :
    ∀ z∈floorSet M r, pois M r < z := by
  intro z hz
  obtain ⟨_,⟨j,rfl⟩,le⟩ := (floor_dominance M r hM).2 z hz
  have bound := ((tail_exact M r (firstFull M) hM (full_after_observed M hM)).2 high).2
    (j + firstFull M) (by omega)
  exact bound.trans_le le

theorem exact_confidences (M r : ℕ) (hM : 0 < M) :
    sInf (tailSet M r (M+1)) = (if 3*r < M then fixed M r (M+1) else pois M r) ∧
    sInf (floorSet M r) = (if 3*r < M then fixed M r (firstFull M) else pois M r) := by
  have H := tail_exact M r (M+1) hM (by omega)
  have F := tail_exact M r (firstFull M) hM (full_after_observed M hM)
  obtain ⟨bounds,mem⟩ := floor_lower_equiv M r hM
  have ne : (floorSet M r).Nonempty := ⟨_,mem⟩
  by_cases low : 3*r < M
  · simp only [ite_eq_left low]
    have hb : fixed M r (firstFull M)∈lowerBounds (floorSet M r) := by
      rw [bounds]; exact (F.1 low).1.2
    exact ⟨(H.1 low).1.csInf_eq, (show IsLeast (floorSet M r) _ from ⟨mem,hb⟩).csInf_eq⟩
  · simp only [ite_eq_right low]
    have hg := (F.2 (by omega)).1
    have hfg : IsGLB (floorSet M r) (pois M r) := by
      simpa only [IsGLB,bounds] using hg
    exact ⟨(H.2 (by omega)).1.csInf_eq (Set.range_nonempty _),hfg.csInf_eq ne⟩

theorem poisson_iff (M r : ℕ) (hM : 0 < M) :
    (sInf (tailSet M r (M+1)) = pois M r ↔ M ≤ 3*r) ∧
    (sInf (floorSet M r) = pois M r ↔ M ≤ 3*r) := by
  obtain ⟨ht,hf⟩ := exact_confidences M r hM
  rw [ht,hf]
  by_cases low : 3*r < M
  · have a := (tail_exact M r (M+1) hM (by omega)).1 low
    have b := (tail_exact M r (firstFull M) hM (full_after_observed M hM)).1 low
    simp [low,a.2.ne,b.2.ne,show ¬M ≤ 3*r by omega]
  · simp [low,show M ≤ 3*r by omega]

end Dollo
