module

public import PhyloGrammar.Model

@[expose] public section

open scoped BigOperators Matrix

namespace PhyloGrammar

variable {N R Γ : Type*} {d : ℕ}
  [finiteN : Fintype N] [DecidableEq N] [Fintype R] [DecidableEq Γ]

omit [Fintype N] in
private theorem silent_bounds (g : Grammar N R (Obs d Γ)) (hg : Proper g)
    (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (r : R) :
    0 ≤ silentAt g z r ∧ silentAt g z r ≤ silentAt g 1 r ∧ silentAt g 1 r ≤ g.mass r := by
  have nonnegative := mul_nonneg (hg.1 r) (pow_nonneg hz.1 (g.markedCount r))
  have upper : g.mass r * z ^ g.markedCount r ≤ g.mass r :=
    mul_le_of_le_one_right (hg.1 r) (pow_le_one₀ hz.1 hz.2)
  cases hf : g.form r <;> simp only [silentAt, hf, one_pow, mul_one]
  case leaf => split <;> simp_all [hg.1]
  case unary => split <;> simp_all [hg.1]
  case binary => exact ⟨nonnegative, upper, le_rfl⟩

omit [Fintype N] [DecidableEq N] in
private theorem child_bounds {Y : Type*} (f : Form N Y) (q : N → ℝ)
    (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ childFactor f q ∧ childFactor f q ≤ 1 := by
  cases f with
  | leaf => exact ⟨zero_le_one, le_rfl⟩
  | unary _ b => exact hq b
  | binary _ b c =>
    exact ⟨mul_nonneg (hq b).1 (hq c).1,
      (mul_le_of_le_one_right (hq b).1 (hq c).2).trans (hq b).2⟩

omit [Fintype N] [DecidableEq N] in
private theorem child_mono {Y : Type*} (f : Form N Y) (p q : N → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hpq : p ≤ q) :
    childFactor f p ≤ childFactor f q := by
  cases f with
  | leaf => exact le_rfl
  | unary _ b => exact hpq b
  | binary _ b c => exact mul_le_mul (hpq b) (hpq c) (hp c) ((hp b).trans (hpq b))

omit [Fintype N] in
theorem nullable_map_closed (g : Grammar N R (Obs d Γ)) (hg : Proper g)
    (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (q : N → ℝ)
    (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) (a : N) :
    qMap g z q a ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · unfold qMap
    apply Finset.sum_nonneg
    intro r _
    split
    · exact mul_nonneg (silent_bounds g hg z hz r).1 (child_bounds _ _ hq).1
    · exact le_rfl
  · rw [← hg.2.1 a]
    unfold qMap
    apply Finset.sum_le_sum
    intro r _
    split
    · exact (mul_le_of_le_one_right (silent_bounds g hg z hz r).1
        (child_bounds _ _ hq).2).trans
        ((silent_bounds g hg z hz r).2.1.trans (silent_bounds g hg z hz r).2.2)
    · exact le_rfl

omit [Fintype N] in
theorem nullable_map_mono (g : Grammar N R (Obs d Γ)) (hg : Proper g)
    (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (p q : N → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hpq : p ≤ q) : qMap g z p ≤ qMap g z q := by
  intro a
  unfold qMap
  apply Finset.sum_le_sum
  intro r _
  split
  · exact mul_le_mul_of_nonneg_left (child_mono (g.form r) p q hp hpq)
      (silent_bounds g hg z hz r).1
  · exact le_rfl

private theorem derivative_sum {Y : Type*} (f : Form N Y) (v : N → ℝ) :
    (∑ b, derivativeFactor f (fun _ => 1) b * v b) =
      match f with
      | .leaf _ _ _ => 0
      | .unary _ b _ _ => v b
      | .binary _ b c => v b + v c := by
  cases f <;>
    simp [derivativeFactor, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem child_growth {Y : Type*} (f : Form N Y) (p q v : N → ℝ) (δ : ℝ)
    (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1)
    (hpq : p ≤ q) (hδ : ∀ a, q a - p a ≤ δ * v a) :
    childFactor f q - childFactor f p ≤
      δ * (∑ b, derivativeFactor f (fun _ => 1) b * v b) := by
  rw [derivative_sum]
  cases f with
  | leaf => simp [childFactor]
  | unary _ b => simpa [childFactor] using hδ b
  | binary _ b c =>
    change q b * q c - p b * p c ≤ δ * (v b + v c)
    calc
      q b * q c - p b * p c = q b * (q c - p c) + (q b - p b) * p c := by ring
      _ ≤ (q c - p c) + (q b - p b) := add_le_add
        (mul_le_of_le_one_left (sub_nonneg.mpr (hpq c)) (hq b).2)
        (mul_le_of_le_one_right (sub_nonneg.mpr (hpq b)) (hp c).2)
      _ ≤ δ * v c + δ * v b := add_le_add (hδ c) (hδ b)
      _ = δ * (v b + v c) := by ring

private theorem map_growth (g : Grammar N R (Obs d Γ)) (hg : Proper g) (z : ℝ)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) (p q v : N → ℝ) (δ : ℝ)
    (hp : ∀ a, p a ∈ Set.Icc (0 : ℝ) 1) (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1)
    (hpq : p ≤ q) (hδ : ∀ a, q a - p a ≤ δ * v a) (a : N) :
    qMap g z q a - qMap g z p a ≤ δ * (∑ b, jac g 1 (fun _ => 1) a b * v b) := by
  classical
  unfold qMap jac
  rw [← Finset.sum_sub_distrib]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  by_cases hr : (g.form r).parent = a
  · simp only [hr, ite_true, mul_assoc, ← Finset.mul_sum]
    rw [← mul_sub, mul_left_comm δ (silentAt g 1 r)]
    exact ((mul_le_mul_of_nonneg_right (silent_bounds g hg z hz r).2.1
        (sub_nonneg.mpr (child_mono _ _ _ (fun b => (hp b).1) hpq)))).trans
      (mul_le_mul_of_nonneg_left (child_growth _ _ _ _ _ hp hq hpq hδ)
        (silent_bounds g hg 1 (by simp) r).1)
  · simp [hr]

include finiteN in
theorem nullable_unique (g : Grammar N R (Obs d Γ)) (hg : Proper g)
    (hc : SilentContractive g) (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ∃! q : N → ℝ, (∀ a, q a ∈ Set.Icc (0 : ℝ) 1) ∧ qMap g z q = q := by
  classical
  let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
  let mmap : (N → Set.Icc (0 : ℝ) 1) →o (N → Set.Icc (0 : ℝ) 1) :=
    { toFun := fun q a => ⟨qMap g z (fun b => (q b).1) a,
        nullable_map_closed g hg z hz _ (fun b => (q b).2) a⟩
      monotone' := fun p q hpq a => nullable_map_mono g hg z hz _ _
        (fun b => (p b).2.1) hpq a }
  let p (a : N) := (mmap.lfp a).1
  have hp (a : N) : p a ∈ Set.Icc (0 : ℝ) 1 := (mmap.lfp a).2
  have fp : qMap g z p = p := by
    funext a
    exact congrArg (fun f : N → Set.Icc (0 : ℝ) 1 => (f a).1) mmap.map_lfp
  refine ⟨p, ⟨hp, fp⟩, ?_⟩
  rintro q ⟨hq, fq⟩
  let lift (a : N) : Set.Icc (0 : ℝ) 1 := ⟨q a, hq a⟩
  have liftFixed : mmap lift = lift := by
    funext a
    apply Subtype.ext
    exact congrFun fq a
  have hpq : p ≤ q := mmap.lfp_le_fixed liftFixed
  obtain ⟨v, c, hv, _, hc1, hr⟩ := hc
  let ratios := insert (0 : ℝ) (Finset.univ.image fun a => (q a - p a) / v a)
  have nonempty : ratios.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let δ := ratios.max' nonempty
  have δnonneg : 0 ≤ δ := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hδ (a : N) : q a - p a ≤ δ * v a := by
    apply (div_le_iff₀ (hv a)).mp
    have mem : (q a - p a) / v a ∈ ratios := by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    exact Finset.le_max' _ _ mem
  have improve (a : N) : (q a - p a) / v a ≤ δ * c := by
    apply (div_le_iff₀ (hv a)).mpr
    rw [← congrFun fq a, ← congrFun fp a]
    exact (map_growth g hg z hz p q v δ hp hq hpq hδ a).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hr a) δnonneg)
  have δzero : δ = 0 := by
    rcases Finset.mem_insert.mp (ratios.max'_mem nonempty) with h | h
    · exact h
    · obtain ⟨a, _, heq⟩ := Finset.mem_image.mp h
      have hsmall := improve a
      rw [heq] at hsmall
      by_contra hne
      exact (not_le_of_gt (mul_lt_of_lt_one_right (lt_of_le_of_ne δnonneg (Ne.symm hne)) hc1)) hsmall
  funext a
  have hbound := hδ a
  rw [δzero, zero_mul] at hbound
  exact le_antisymm (sub_nonpos.mp hbound) (hpq a)

omit [Fintype N] in
theorem nullable_brackets (g : Grammar N R (Obs d Γ)) (hg : Proper g)
    (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (q : N → ℝ)
    (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) (fixed : qMap g z q = q) (k : ℕ) :
    (∀ a, ((qMap g z)^[k] (fun _ => 0)) a ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ a, ((qMap g z)^[k] (fun _ => 1)) a ∈ Set.Icc (0 : ℝ) 1) ∧
    (qMap g z)^[k] (fun _ => 0) ≤ q ∧ q ≤ (qMap g z)^[k] (fun _ => 1) := by
  induction k with
  | zero => exact ⟨fun _ => by simp, fun _ => by simp, fun a => (hq a).1, fun a => (hq a).2⟩
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    refine ⟨nullable_map_closed g hg z hz _ ih.1, nullable_map_closed g hg z hz _ ih.2.1, ?_, ?_⟩
    · conv_rhs => rw [← fixed]
      exact nullable_map_mono g hg z hz _ _ (fun a => (ih.1 a).1) ih.2.2.1
    · conv_lhs => rw [← fixed]
      exact nullable_map_mono g hg z hz _ _ (fun a => (hq a).1) ih.2.2.2

omit [Fintype N] in
private theorem jac_bounds (g : Grammar N R (Obs d Γ)) (hg : Proper g)
    (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) (q : N → ℝ)
    (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) (a b : N) :
    0 ≤ jac g z q a b ∧ jac g z q a b ≤ jac g 1 (fun _ => 1) a b := by
  have df (f : Form N (Obs d Γ)) :
      0 ≤ derivativeFactor f q b ∧ derivativeFactor f q b ≤ derivativeFactor f (fun _ => 1) b := by
    cases f with
    | leaf => simp [derivativeFactor]
    | unary _ c => by_cases hc : c = b <;> simp [derivativeFactor, hc]
    | binary _ c e =>
      by_cases hc : c = b <;> by_cases he : e = b <;>
        simp [derivativeFactor, hc, he, (hq c).1, (hq e).1, (hq c).2, (hq e).2]
      have hb := hq b
      constructor <;> linarith [hb.1, hb.2]
  unfold jac
  constructor
  · apply Finset.sum_nonneg
    intro r _
    split
    · exact mul_nonneg (silent_bounds g hg z hz r).1 (df (g.form r)).1
    · exact le_rfl
  · apply Finset.sum_le_sum
    intro r _
    split
    · exact mul_le_mul (silent_bounds g hg z hz r).2.1 (df (g.form r)).2
        (df (g.form r)).1 ((silent_bounds g hg z hz r).1.trans (silent_bounds g hg z hz r).2.1)
    · exact le_rfl

omit [DecidableEq N] in
private theorem weighted_fixed_zero (J : Matrix N N ℝ) (nonnegative : ∀ a b, 0 ≤ J a b)
    (v : N → ℝ) (hv : ∀ a, 0 < v a) (c : ℝ) (hc : c < 1)
    (row_bound : ∀ a, ∑ b, J a b * v b ≤ c * v a) (x : N → ℝ)
    (fixed : J.mulVec x = x) : x = 0 := by
  classical
  let ratios := insert (0 : ℝ) (Finset.univ.image fun a => |x a| / v a)
  have nonempty : ratios.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let M := ratios.max' nonempty
  have hM : 0 ≤ M := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have bound (a : N) : |x a| ≤ M * v a := by
    apply (div_le_iff₀ (hv a)).mp
    have mem : |x a| / v a ∈ ratios :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
    exact Finset.le_max' _ _ mem
  have improve (a : N) : |x a| / v a ≤ M * c := by
    apply (div_le_iff₀ (hv a)).mpr
    calc
      |x a| = |∑ b, J a b * x b| := by
        rw [← congrFun fixed a, Matrix.mulVec, dotProduct]
      _ ≤ ∑ b, |J a b * x b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, J a b * (M * v b) := by
        apply Finset.sum_le_sum
        intro b _
        rw [abs_mul, abs_of_nonneg (nonnegative a b)]
        exact mul_le_mul_of_nonneg_left (bound b) (nonnegative a b)
      _ = M * ∑ b, J a b * v b := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ M * c * v a := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (row_bound a) hM
  have hz : M = 0 := by
    rcases Finset.mem_insert.mp (ratios.max'_mem nonempty) with h | h
    · exact h
    · obtain ⟨a, _, heq⟩ := Finset.mem_image.mp h
      have too_small := improve a
      rw [heq] at too_small
      by_contra hne
      exact (not_le_of_gt (mul_lt_of_lt_one_right (lt_of_le_of_ne hM (Ne.symm hne)) hc)) too_small
  funext a
  have h := bound a
  rw [hz, zero_mul, abs_nonpos_iff] at h
  exact h

theorem same_span_closure (g : Grammar N R (Obs d Γ)) (hg : Proper g)
    (hc : SilentContractive g) (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (q : N → ℝ) (hq : ∀ a, q a ∈ Set.Icc (0 : ℝ) 1) (inside shorter : N → ℝ)
    (recurrence : inside - (jac g z q).mulVec inside = shorter) :
    inside = ((1 : Matrix N N ℝ) - jac g z q)⁻¹ *ᵥ shorter := by
  classical
  let J := jac g z q
  obtain ⟨v, c, hv, _, hc1, rows⟩ := hc
  have row_bound (a : N) : ∑ b, J a b * v b ≤ c * v a := by
    apply le_trans _ (rows a)
    apply Finset.sum_le_sum
    intro b _
    exact mul_le_mul_of_nonneg_right (jac_bounds g hg z hz q hq a b).2 (hv b).le
  let M : Matrix N N ℝ := 1 - J
  have hdet : IsUnit M.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    obtain ⟨x, hx, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    have hfixed : J.mulVec x = x := by
      change M.mulVec x = 0 at hx0
      rw [show M = 1 - J by rfl, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hx0
      exact hx0.symm
    exact hx (weighted_fixed_zero J (fun a b => (jac_bounds g hg z hz q hq a b).1)
      v hv c hc1 row_bound x hfixed)
  have eqn : M.mulVec inside = shorter := by
    simpa [M, J, Matrix.sub_mulVec] using recurrence
  change inside = M⁻¹ *ᵥ shorter
  rw [← eqn, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- The marked series has the posterior-count numerator as its left derivative
whenever the weighted first moment is summable. -/
theorem marked_count_derivative {H : Type*} (weight : H → ℝ) (count : H → ℕ)
    (nonnegative : ∀ h, 0 ≤ weight h) (masses : Summable weight)
    (first_moment : Summable (fun h => weight h * (count h : ℝ))) :
    HasDerivWithinAt (fun z : ℝ => ∑' h, weight h * z ^ count h)
      (∑' h, weight h * (count h : ℝ)) (Set.Icc (0 : ℝ) 1) 1 := by
  let term (h : H) (z : ℝ) := weight h * z ^ count h
  let domain := Set.Icc (0 : ℝ) 1 \ ({1} : Set ℝ)
  have eventually_in : ∀ᶠ z in nhdsWithin (1 : ℝ) domain, z ∈ domain :=
    self_mem_nhdsWithin
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have termLimit (h : H) :
      Filter.Tendsto (slope (term h) 1) (nhdsWithin 1 domain)
        (nhds (weight h * (count h : ℝ))) := by
    apply hasDerivWithinAt_iff_tendsto_slope.mp
    have hd : HasDerivAt (term h) (weight h * (count h : ℝ)) 1 := by
      simpa [term] using (hasDerivAt_pow (count h) (1 : ℝ)).const_mul (weight h)
    exact hd.hasDerivWithinAt
  have dominated :
      ∀ᶠ z in nhdsWithin (1 : ℝ) domain, ∀ h, ‖slope (term h) 1 z‖ ≤ weight h * (count h : ℝ) := by
    filter_upwards [eventually_in] with z hz h
    have hbox : z ∈ Set.Icc (0 : ℝ) 1 := hz.1
    have hne : z ≠ 1 := hz.2
    rw [slope_def_field, Real.norm_eq_abs, show term h z - term h 1 =
      weight h * (z ^ count h - 1 ^ count h) by unfold term; ring,
      abs_div, abs_mul, abs_of_nonneg (nonnegative h), mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (nonnegative h)
    apply (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))).mpr
    simpa [abs_of_nonneg hbox.1, max_eq_right hbox.2, mul_comm]
      using abs_pow_sub_pow_le (a := z) (b := (1 : ℝ)) (n := count h)
  have limit := tendsto_tsum_of_dominated_convergence first_moment termLimit dominated
  apply limit.congr'
  filter_upwards [eventually_in] with z hz
  have summableZ : Summable (fun h => term h z) :=
    masses.of_nonneg_of_le
      (fun h => mul_nonneg (nonnegative h) (pow_nonneg hz.1.1 _))
      (fun h => mul_le_of_le_one_right (nonnegative h) (pow_le_one₀ hz.1.1 hz.1.2))
  have summableOne : Summable (fun h => term h 1) := by simpa [term] using masses
  simp only [slope_def_field, tsum_div_const]
  rw [summableZ.tsum_sub summableOne]

theorem em_jensen {H : Type*} (old new : H → ℝ)
    (ho : ∀ h, 0 ≤ old h) (hn : ∀ h, 0 ≤ new h)
    (hpos : ∀ h, 0 < old h → 0 < new h)
    (hso : Summable old) (hsn : Summable new) (_hm : 0 < ∑' h, old h)
    (hq : Summable (fun h => old h * Real.log (new h / old h)))
    (hj : 0 ≤ ∑' h, old h * Real.log (new h / old h)) :
    (∑' h, old h) ≤ ∑' h, new h := by
  have point (h : H) : old h * Real.log (new h / old h) ≤ new h - old h := by
    rcases (ho h).eq_or_lt with hz | hp
    · simpa [← hz] using hn h
    · calc
        old h * Real.log (new h / old h) ≤ old h * (new h / old h - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hpos h hp) hp)) hp.le
        _ = new h - old h := by field_simp
  have bound := hj.trans (hq.tsum_le_tsum point (hsn.sub hso))
  rwa [hsn.tsum_sub hso, sub_nonneg] at bound

end PhyloGrammar
