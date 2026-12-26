module
public import FastMulRFS.Robustness

@[expose] public section

namespace FastMulRFS
open scoped BigOperators
open Filter Topology

/-- Exact positivity of expectations in the finite independent-gene model. -/
theorem expectation_nonneg (rs : List Rates) (hv : ∀ r ∈ rs, r.Valid)
    (f : List Outcome → ℝ) (hf : ∀ xs, 0 ≤ f xs) : 0 ≤ expectation rs f := by
  induction rs generalizing f with
  | nil => exact hf []
  | cons r rs ih =>
    have hr := hv r (by simp)
    have hrest : ∀ t ∈ rs, t.Valid := fun t ht => hv t (by simp [ht])
    simp only [expectation]
    exact add_nonneg (add_nonneg
      (mul_nonneg hr.1 (ih hrest _ (fun xs => hf _)))
      (mul_nonneg (by linarith [hr.2.2]) (ih hrest _ (fun xs => hf _))))
      (mul_nonneg hr.2.1 (ih hrest _ (fun xs => hf _)))

theorem expectation_mono (rs : List Rates) (hv : ∀ r ∈ rs, r.Valid)
    (f g : List Outcome → ℝ) (hfg : ∀ xs, f xs ≤ g xs) :
    expectation rs f ≤ expectation rs g := by
  induction rs generalizing f g with
  | nil => exact hfg []
  | cons r rs ih =>
    have hr := hv r (by simp)
    have hrest : ∀ t ∈ rs, t.Valid := fun t ht => hv t (by simp [ht])
    simp only [expectation]
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (ih hrest _ _ (fun xs => hfg _)) hr.1)
      (mul_le_mul_of_nonneg_left (ih hrest _ _ (fun xs => hfg _)) (by linarith [hr.2.2])))
      (mul_le_mul_of_nonneg_left (ih hrest _ _ (fun xs => hfg _)) hr.2.1)

theorem expectation_const (rs : List Rates) (c : ℝ) :
    expectation rs (fun _ => c) = c := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [expectation,ih]; ring

theorem tail_nonneg (rs : List Rates) (hv : ∀ r ∈ rs, r.Valid) (a : ℤ) :
    0 ≤ tail rs a :=
  expectation_nonneg rs hv _ (fun _ => indicator_nonneg _)

theorem tail_le_one (rs : List Rates) (hv : ∀ r ∈ rs, r.Valid) (a : ℤ) :
    tail rs a ≤ 1 := by
  calc
    tail rs a ≤ expectation rs (fun _ => 1) :=
      expectation_mono rs hv _ _ (fun _ => indicator_le_one _)
    _ = 1 := expectation_const _ _

theorem tail_cons (r : Rates) (rs : List Rates) (a : ℤ) :
    tail (r :: rs) a = r.p * tail rs (a+1) +
      (1-r.p-r.q) * tail rs a + r.q * tail rs (a-1) := by
  simp [tail,expectation,walk,increment,sub_eq_add_neg,add_assoc]

/-- Chernoff bound derived directly from the finite product law, with a common
exponential tilt. Nonidentical gene probabilities are allowed. Formal part of `thm:product`. -/
theorem tail_le_moment (rs : List Rates) (hv : ∀ r ∈ rs, r.Valid)
    (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (a : ℤ) :
    tail rs a ≤ z^a * moment rs z := by
  classical
  induction rs generalizing a with
  | nil =>
    simp only [tail,expectation,walk,add_zero,moment,List.map_nil,List.prod_nil,mul_one]
    by_cases ha : a ≤ 0
    · simpa [indicator,ha] using one_le_zpow_of_nonpos₀ hz hz1 ha
    · simpa [indicator,ha] using (zpow_nonneg hz.le a)
  | cons r rs ih =>
    have hr := hv r (by simp)
    have hrest : ∀ t ∈ rs, t.Valid := fun t ht => hv t (by simp [ht])
    rw [tail_cons]
    calc
      r.p * tail rs (a+1) + (1-r.p-r.q) * tail rs a + r.q * tail rs (a-1) ≤
          r.p * (z^(a+1) * moment rs z) +
          (1-r.p-r.q) * (z^a * moment rs z) + r.q * (z^(a-1) * moment rs z) :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (ih hrest (a+1)) hr.1)
          (mul_le_mul_of_nonneg_left (ih hrest a) (by linarith [hr.2.2])))
          (mul_le_mul_of_nonneg_left (ih hrest (a-1)) hr.2.1)
      _ = z^a * moment (r::rs) z := by
        rw [zpow_add₀ hz.ne' a 1]
        rw [show a-1 = a + (-1) by omega, zpow_add₀ hz.ne' a (-1)]
        simp only [zpow_one,zpow_neg_one,moment,List.map_cons,List.prod_cons,factor,div_eq_mul_inv]
        ring

/-- Any decoder whose failure risk vanishes on positive witness surplus
inherits the categorical tail bound. The deterministic RF certificate supplies
exactly that vanishing condition. -/
theorem decoder_risk_le (rs : List Rates) (hv : ∀ r ∈ rs, r.Valid)
    (risk : List Outcome → ℝ)
    (hr : ∀ xs, risk xs ≤ indicator (walk xs ≤ 0))
    (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) :
    expectation rs risk ≤ moment rs z := by
  calc
    expectation rs risk ≤ tail rs 0 :=
      expectation_mono rs hv _ _ (fun xs => by simpa [tail] using hr xs)
    _ ≤ moment rs z := by simpa using tail_le_moment rs hv z hz hz1 0

theorem iid_tilt_bound (p q : ℝ) (hv : (Rates.mk p q).Valid)
    (z : ℝ) (hz : 0 < z) (hz1 : z ≤ 1) (m : ℕ) :
    iidFailure p q m ≤ (1-p-q+p*z+q/z)^m := by
  have h := tail_le_moment (List.replicate m (Rates.mk p q))
    (fun r hr => by rcases List.mem_replicate.mp hr with ⟨_,rfl⟩; exact hv) z hz hz1 0
  simpa [iidFailure,moment,factor] using h

theorem rational_tilt_bounds (p q : ℝ) (hq : 0 ≤ q) (hqp : q < p) :
    0 < rationalTilt p q ∧ rationalTilt p q ≤ 1 := by
  have hp : 0 < p := lt_of_le_of_lt hq hqp
  constructor
  · exact div_pos (by linarith) (by positivity)
  · apply (div_le_one (by positivity : 0 < 2*p)).mpr
    linarith

theorem rational_factor_identity (p q : ℝ) (hq : 0 ≤ q) (hqp : q < p) :
    factor ⟨p,q⟩ (rationalTilt p q) = rationalFactor p q := by
  have hp : p ≠ 0 := ne_of_gt (lt_of_le_of_lt hq hqp)
  have hpq : p+q ≠ 0 := by linarith
  unfold factor rationalTilt rationalFactor
  field_simp [hp,hpq]
  <;> ring

theorem rational_factor_bounds (p q : ℝ) (hv : (Rates.mk p q).Valid) (hqp : q < p) :
    0 ≤ rationalFactor p q ∧ rationalFactor p q < 1 := by
  have hq : 0 ≤ q := hv.2.1
  have hp : 0 < p := lt_of_le_of_lt hq hqp
  have ht := rational_tilt_bounds p q hq hqp
  constructor
  · rw [← rational_factor_identity p q hq hqp]
    unfold factor
    exact add_nonneg (add_nonneg (by linarith [hv.2.2]) (mul_nonneg hv.1 ht.1.le))
      (div_nonneg hq ht.1.le)
  · unfold rationalFactor
    have hsq : 0 < (p-q)^2 := sq_pos_of_pos (by linarith)
    have hden : 0 < 2*(p+q) := by positivity
    have hquot := div_pos hsq hden
    linarith

/-- An explicit square-root-free geometric bound, valid also at q=0. Formal part of `thm:iid`. -/
theorem iid_geometric_bound (p q : ℝ) (hv : (Rates.mk p q).Valid)
    (hqp : q < p) (m : ℕ) : iidFailure p q m ≤ (rationalFactor p q)^m := by
  have ht := rational_tilt_bounds p q hv.2.1 hqp
  have h := iid_tilt_bound p q hv (rationalTilt p q) ht.1 ht.2 m
  change iidFailure p q m ≤ (factor ⟨p,q⟩ (rationalTilt p q))^m at h
  simpa [rational_factor_identity p q hv.2.1 hqp] using h

/-- Statistical consistency of the robust certificate for every p>q. -/
theorem iid_failure_tendsto_zero (p q : ℝ) (hv : (Rates.mk p q).Valid) (hqp : q < p) :
    Tendsto (iidFailure p q) atTop (𝓝 0) := by
  have hc := rational_factor_bounds p q hv hqp
  apply squeeze_zero
  · intro n
    exact tail_nonneg _ (fun r hr => by rcases List.mem_replicate.mp hr with ⟨_,rfl⟩; exact hv) _
  · exact iid_geometric_bound p q hv hqp
  · exact tendsto_pow_atTop_nhds_zero_of_lt_one hc.1 hc.2

/-- If no adversarial category can occur, one witness is sufficient and the
certificate failure probability is exactly the product of no-witness probabilities. -/
theorem tail_zeroq_pos (rs : List Rates) (hq : ∀ r ∈ rs, r.q = 0) (a : ℤ) (ha : 0 < a) :
    tail rs a = 0 := by
  classical
  induction rs generalizing a with
  | nil => simp [tail,expectation,walk,indicator,show ¬a ≤ 0 by omega]
  | cons r rs ih =>
    have hr := hq r (by simp)
    have hrest : ∀ t ∈ rs, t.q = 0 := fun t ht => hq t (by simp [ht])
    rw [tail_cons,hr,ih hrest (a+1) (by omega),ih hrest a ha]
    ring

/-- Formal part of `thm:product`. -/
theorem tail_zeroq (rs : List Rates) (hq : ∀ r ∈ rs, r.q = 0) :
    tail rs 0 = (rs.map (fun r => 1-r.p)).prod := by
  classical
  induction rs with
  | nil => simp [tail,expectation,walk,indicator]
  | cons r rs ih =>
    have hr := hq r (by simp)
    have hrest : ∀ t ∈ rs, t.q = 0 := fun t ht => hq t (by simp [ht])
    rw [tail_cons,hr,zero_add,tail_zeroq_pos rs hrest 1 (by norm_num),ih hrest]
    simp

/-- The optimal exponential factor, written with square-root probability coordinates. Formal part of `thm:iid`. -/
theorem optimal_factor (u v z : ℝ) (hz : 0 < z) :
    1-(u-v)^2 ≤ factor ⟨u^2,v^2⟩ z := by
  calc
    1-(u-v)^2 ≤ (1-(u-v)^2) + (u*z-v)^2/z :=
      le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hz.le)
    _ = factor ⟨u^2,v^2⟩ z := by
      unfold factor
      field_simp [hz.ne']
      <;> ring

/-- Exact optimized categorical Chernoff bound, including its best tilt. Formal part of `thm:iid`. -/
theorem iid_optimal_bound (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (hvu : v < u) (hs : u^2+v^2 ≤ 1) (m : ℕ) :
    iidFailure (u^2) (v^2) m ≤ (1-(u-v)^2)^m := by
  have hz : 0 < v/u := div_pos hv hu
  have hz1 : v/u ≤ 1 := (div_le_one hu).mpr hvu.le
  have hvalid : (Rates.mk (u^2) (v^2)).Valid := ⟨sq_nonneg _,sq_nonneg _,hs⟩
  have h := iid_tilt_bound (u^2) (v^2) hvalid (v/u) hz hz1 m
  have he : 1-u^2-v^2+u^2*(v/u)+v^2/(v/u) = 1-(u-v)^2 := by
    field_simp [hu.ne',hv.ne']
    <;> ring
  simpa [he] using h

end FastMulRFS
