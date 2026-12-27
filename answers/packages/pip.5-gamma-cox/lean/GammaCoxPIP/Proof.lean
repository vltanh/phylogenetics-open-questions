module

public import GammaCoxPIP.Core

@[expose] public section

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

namespace GammaCoxPIP

noncomputable section

theorem gamma_tilt_density (a b u x : ℝ) (hb : 0 < b) (hu : 0 ≤ u) :
    gammaPDFReal a b x * exp (-(u * x)) =
      (b / (b + u)) ^ a * gammaPDFReal a (b + u) x := by
  have hp : 0 < b + u := by linarith
  unfold gammaPDFReal
  split <;> rename_i hx
  · rw [Real.div_rpow (le_of_lt hb) (le_of_lt hp)]
    have hn : (b + u) ^ a ≠ 0 := (Real.rpow_pos_of_pos hp a).ne'
    rw [show -( (b + u) * x) = -(b * x) + -(u * x) by ring, Real.exp_add]
    field_simp
  · simp

private theorem rising_succ (a : ℝ) (k : ℕ) :
    rising a (k + 1) = rising a k * (a + (k : ℝ)) := by
  simp [rising, Finset.prod_range_succ]

theorem gamma_rising (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Gamma (a + (k : ℝ)) = Gamma a * rising a k := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    have hne : a + (k : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hne, ih, rising_succ]
    ring

theorem gamma_moment_density (a b x : ℝ) (ha : 0 < a) (hb : 0 < b) (hx : 0 < x)
    (k : ℕ) :
    (x ^ k) * gammaPDFReal a b x =
      (rising a k / b ^ k) * gammaPDFReal (a + (k : ℝ)) b x := by
  have hΓ := (Real.Gamma_pos_of_pos ha).ne'
  have hΓk := (Real.Gamma_pos_of_pos (by positivity : 0 < a + (k : ℝ))).ne'
  have hrising : rising a k ≠ 0 := fun hz => hΓk (by rw [gamma_rising a ha, hz, mul_zero])
  simp only [gammaPDFReal, hx.le, ↓reduceIte]
  rw [Real.rpow_add hb, Real.rpow_natCast, gamma_rising a ha,
    show a + (k : ℝ) - 1 = (k : ℝ) + (a - 1) by ring, Real.rpow_add hx, Real.rpow_natCast]
  field_simp

private theorem gamma_integral_density {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ → ℝ) :
    (∫ x, g x ∂gammaMeasure a b) = ∫ x, gammaPDFReal a b x * g x := by
  have hm : Measurable (gammaPDF a b) := (measurable_gammaPDFReal a b).ennreal_ofReal
  have ht : ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF a b x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm ht]
  apply integral_congr_ae
  filter_upwards with x
  simp [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hb x), smul_eq_mul]

theorem gamma_tilt_integral {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u)
    (g : ℝ → ℝ) :
    (∫ x, exp (-(u * x)) * g x ∂gammaMeasure a b) =
      (b / (b + u)) ^ a * ∫ x, g x ∂gammaMeasure a (b + u) := by
  have hp : 0 < b + u := by linarith
  rw [gamma_integral_density ha hb, gamma_integral_density ha hp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [← mul_assoc, gamma_tilt_density a b u x hb hu, mul_assoc]

theorem gamma_power_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (∫ x, x ^ k ∂gammaMeasure a b) = rising a k / b ^ k := by
  have hpos : 0 < a + (k : ℝ) := by positivity
  let _ : IsProbabilityMeasure (gammaMeasure (a + (k : ℝ)) b) :=
    isProbabilityMeasure_gammaMeasure hpos hb
  have normed : (∫ x, gammaPDFReal (a + (k : ℝ)) b x) = 1 := by
    have h : (∫ _ : ℝ, (1 : ℝ) ∂gammaMeasure (a + (k : ℝ)) b) = 1 := by simp
    rw [gamma_integral_density hpos hb] at h
    simpa using h
  rw [gamma_integral_density ha hb]
  have al : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]
    simp
  calc
    _ = ∫ x, (rising a k / b ^ k) * gammaPDFReal (a + (k : ℝ)) b x := by
      apply integral_congr_ae
      filter_upwards [al] with x hx
      by_cases hp : 0 < x
      · rw [mul_comm (gammaPDFReal a b x), gamma_moment_density a b x ha hb hp k]
      · have hn : ¬ 0 ≤ x := by linarith [lt_of_le_of_ne (not_lt.mp hp) hx]
        simp [gammaPDFReal, hn]
    _ = _ := by rw [integral_const_mul, normed, mul_one]

variable {m : ℕ} {A : Type*} [Fintype A] {T : Tree m}

private theorem survival_bounds (M : Model T A) (v : Fin m) (hv : v ≠ T.root) :
    0 ≤ survival M v ∧ survival M v ≤ 1 := by
  have hp := mul_pos M.deletion_pos (T.length_pos v hv)
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩

private theorem gap_term_bounds (d g : ℝ)
    (hd : 0 ≤ d ∧ d ≤ 1) (hg : 0 ≤ g ∧ g ≤ 1) :
    0 ≤ 1 - d + d * g ∧ 1 - d + d * g ≤ 1 := by
  constructor
  · exact add_nonneg (sub_nonneg.mpr hd.2) (mul_nonneg hd.1 hg.1)
  · nlinarith [mul_nonneg hd.1 (sub_nonneg.mpr hg.2)]

private theorem gap_bounds (M : Model T A) (fuel : ℕ) (v : Fin m) :
    0 ≤ gapFuel M fuel v ∧ gapFuel M fuel v ≤ 1 := by
  induction fuel generalizing v with
  | zero => simp [gapFuel]
  | succ fuel ih =>
    simp only [gapFuel]
    split
    · norm_num
    · have h (w : Fin m) (hw : w ∈ children T v) :
          0 ≤ 1 - survival M w + survival M w * gapFuel M fuel w ∧
            1 - survival M w + survival M w * gapFuel M fuel w ≤ 1 := by
        have hn : w ≠ T.root := ((Finset.mem_filter.mp hw).2).1
        exact gap_term_bounds _ _ (survival_bounds M w hn) (ih w)
      exact ⟨Finset.prod_nonneg (fun w hw => (h w hw).1),
        Finset.prod_le_one₀ (fun w hw => (h w hw).1) (fun w hw => (h w hw).2)⟩

private theorem arrival_nonneg (M : Model T A) (v : Fin m) : 0 ≤ arrival M v := by
  unfold arrival
  split
  · norm_num
  · exact div_nonneg (sub_nonneg.mpr (survival_bounds M v ‹_›).2) M.deletion_pos.le

theorem visible_nonneg (M : Model T A) (v : Fin m) : 0 ≤ visible M v := by
  exact mul_nonneg (arrival_nonneg M v) (sub_nonneg.mpr (gap_bounds M _ v).2)

private theorem transfer_nonneg (M : Model T A) (v : Fin m) : 0 ≤ transfer M v := by
  unfold transfer
  split
  · norm_num
  · apply mul_nonneg (survival_bounds M v ‹_›).1
    apply Finset.prod_nonneg
    intro w hw
    have hw' : w ∈ children T (T.parent v) := Finset.mem_of_mem_erase hw
    have hn : w ≠ T.root := ((Finset.mem_filter.mp hw').2).1
    exact (gap_term_bounds _ _ (survival_bounds M w hn) (gap_bounds M _ w)).1

private theorem shiftedMoment_nonneg (M : Model T A) (P : Prior m)
    (v : Fin m) (k : ℕ) : 0 ≤ shiftedMoment M P v k := by
  have hr : 0 ≤ rising (P.shape v) k :=
    Finset.prod_nonneg (fun _ _ => add_nonneg (P.shape_pos v).le (Nat.cast_nonneg _))
  unfold shiftedMoment
  exact div_nonneg (mul_nonneg (pow_nonneg (arrival_nonneg M v) _) hr)
    (pow_nonneg (add_nonneg (P.rate_pos v).le (visible_nonneg M v)) _)

theorem transform_coefficient (M : Model T A) (P : Prior m) (v : Fin m)
    (H : Polynomial ℝ) (j : ℕ) :
    (transform M P v H).coeff j = ∑ k ∈ H.support,
      if j ≤ k then H.coeff k * (k.choose j : ℝ) * transfer M v ^ j *
        shiftedMoment M P v (k - j) else 0 := by
  simp only [transform, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range]

theorem transform_degree (M : Model T A) (P : Prior m) (v : Fin m) (H : Polynomial ℝ) :
    (transform M P v H).natDegree ≤ H.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [transform_coefficient]
  apply Finset.sum_eq_zero
  intro k hk
  have h := Polynomial.le_natDegree_of_mem_supp k hk
  simp [show ¬ j ≤ k by omega]

theorem transform_nonnegative (M : Model T A) (P : Prior m) (v : Fin m)
    (H : Polynomial ℝ) (hH : ∀ i, 0 ≤ H.coeff i) (j : ℕ) :
    0 ≤ (transform M P v H).coeff j := by
  rw [transform_coefficient]
  apply Finset.sum_nonneg
  intro k _
  split
  · exact mul_nonneg (mul_nonneg (mul_nonneg (hH k) (Nat.cast_nonneg _))
      (pow_nonneg (transfer_nonneg M v) _)) (shiftedMoment_nonneg M P v _)
  · norm_num

private theorem coefficient_mul_nonneg (p q : Polynomial ℝ)
    (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i) (j : ℕ) :
    0 ≤ (p * q).coeff j := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hp i.1) (hq i.2))

private theorem coefficient_prod_nonneg {ι : Type*} (s : Finset ι)
    (p : ι → Polynomial ℝ) (hp : ∀ i ∈ s, ∀ j, 0 ≤ (p i).coeff j)
    (j : ℕ) : 0 ≤ (∏ i ∈ s, p i).coeff j := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simp [Polynomial.coeff_one]; split <;> norm_num
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact coefficient_mul_nonneg _ _ (hp i (Finset.mem_insert_self _ _))
      (fun k => ih (fun a ha => hp a (Finset.mem_insert_of_mem ha)) k) j

theorem message_coefficients_nonnegative (M : Model T A) (P : Prior m)
    (n : Fin m → ℕ) (fuel : ℕ) (v : Fin m) (j : ℕ) :
    0 ≤ (messageFuel M P n fuel v).coeff j := by
  induction fuel generalizing v j with
  | zero => simp [messageFuel, Polynomial.coeff_one]; split <;> norm_num
  | succ fuel ih =>
    unfold messageFuel
    apply transform_nonnegative
    intro i
    apply coefficient_mul_nonneg
    · intro k
      simp [Polynomial.coeff_X_pow]; split <;> norm_num
    · intro k
      exact coefficient_prod_nonneg _ _ (fun w _ k' => ih w k') k

private def endpointsBounded (block : ℕ → ℕ → ℕ → ℝ) (N k i : ℕ) : ℝ := by
  classical
  exact ∑ b : Fin (k + 1) → Fin (N + 1),
    if Monotone b ∧ (b 0).val = 0 ∧ (b (Fin.last k)).val = i then
      ∏ j : Fin k, block j.val (b j.castSucc).val (b j.succ).val
    else 0

private abbrev appendEndpoint {N k : ℕ} (q : Fin (k + 1) → Fin (N + 1))
    (a : Fin (N + 1)) : Fin (k + 2) → Fin (N + 1) :=
  Fin.snoc (α := fun _ => Fin (N + 1)) q a

private theorem monotone_snoc_iff {N k : ℕ} (q : Fin (k + 1) → Fin (N + 1))
    (a : Fin (N + 1)) :
    Monotone (appendEndpoint q a) ↔ Monotone q ∧ q (Fin.last k) ≤ a := by
  constructor
  · intro h
    constructor
    · intro i j hij
      simpa using h (show i.castSucc ≤ j.castSucc from hij)
    · simpa using h (show (Fin.last k).castSucc ≤ Fin.last (k + 1) by
        exact Fin.le_last _)
  · rintro ⟨h, ha⟩ i j hij
    revert hij
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro _
        exact le_rfl
      · intro _
        simpa using (h (Fin.le_last i')).trans ha
    · refine Fin.lastCases ?_ (fun i' => ?_) i
      · intro impossible
        have hl := Fin.le_last j'.castSucc
        have heq := le_antisymm impossible hl
        have hval := congrArg Fin.val heq
        have hp := j'.isLt
        simp at hval
        omega
      · intro h'
        simpa using h (show i' ≤ j' from h')

private theorem weight_snoc (block : ℕ → ℕ → ℕ → ℝ) {N k : ℕ}
    (b : Fin (k + 1) → Fin (N + 1)) (a : Fin (N + 1)) :
    (∏ j : Fin (k + 1), block j.val ((appendEndpoint b a) j.castSucc).val ((appendEndpoint b a) j.succ).val) =
      (∏ j : Fin k, block j.val (b j.castSucc).val (b j.succ).val) *
        block k (b (Fin.last k)).val a.val := by
  rw [Fin.prod_univ_castSucc]
  simp only [appendEndpoint, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.succ_last,
    Fin.snoc_last, Fin.val_castSucc, Fin.val_last]

private theorem endpoint_last_step (block : ℕ → ℕ → ℕ → ℝ) {N k i : ℕ} (hi : i ≤ N) :
    endpointsBounded block N (k + 1) i =
      ∑ h ∈ Finset.range (i + 1), endpointsBounded block N k h * block k h i := by
  classical
  let a : Fin (N + 1) := ⟨i, by omega⟩
  let B := Fin (k + 1) → Fin (N + 1)
  let prev (b : B) := (b (Fin.last k)).val
  let valid (b : B) := Monotone b ∧ (b 0).val = 0
  let w (b : B) := ∏ j : Fin k, block j.val (b j.castSucc).val (b j.succ).val
  let tail (b : B) := if valid b ∧ prev b ≤ i then w b * block k (prev b) i else 0
  have filter_last (z : Fin (N + 1)) (b : B) :
      (if Monotone (appendEndpoint b z) ∧ ((appendEndpoint b z) 0).val = 0 ∧
          ((appendEndpoint b z) (Fin.last (k + 1))).val = i then
          ∏ j : Fin (k + 1), block j.val ((appendEndpoint b z) j.castSucc).val ((appendEndpoint b z) j.succ).val
        else 0) = if z = a then tail b else 0 := by
    have start : appendEndpoint b z 0 = b 0 := by
      simpa only [Fin.castSucc_zero] using (Fin.snoc_castSucc
        (α := fun _ : Fin (k + 2) => Fin (N + 1)) z b (0 : Fin (k + 1)))
    have finish : appendEndpoint b z (Fin.last (k + 1)) = z :=
      Fin.snoc_last (α := fun _ : Fin (k + 2) => Fin (N + 1)) z b
    simp only [monotone_snoc_iff, start, finish, weight_snoc]
    by_cases hz : z = a
    · subst z
      have connect : (b (Fin.last k) ≤ a) ↔ (b (Fin.last k)).val ≤ i := Iff.rfl
      simp only [tail, valid, prev, w, connect]
      by_cases hm : Monotone b <;> by_cases h0 : b 0 = 0 <;>
        by_cases he : (b (Fin.last k)).val ≤ i <;> simp [a, hm, h0, he]
    · have hv : z.val ≠ i := fun hx => hz (Fin.ext hx)
      simp [hv, hz]
  have first : endpointsBounded block N (k + 1) i = ∑ b : B, tail b := by
    unfold endpointsBounded
    let e := Fin.snocEquiv (fun _ : Fin (k + 2) => Fin (N + 1))
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [e, Fin.snocEquiv_apply]
    calc
      _ = ∑ z : Fin (N + 1), if z = a then ∑ b : B, tail b else 0 := by
        apply Finset.sum_congr rfl
        intro z _
        calc
          _ = ∑ b : B, if z = a then tail b else 0 :=
            Finset.sum_congr rfl (fun b _ => filter_last z b)
          _ = _ := by simp [Finset.sum_ite_irrel]
      _ = _ := by simp [Finset.sum_ite_eq']
  have regroup (b : B) :
      tail b = ∑ h ∈ Finset.range (i + 1),
        (if valid b ∧ prev b = h then w b else 0) * block k h i := by
    by_cases hv : valid b
    · simp only [tail, hv, true_and, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq]
      simp [Finset.mem_range]
    · simp [tail, hv]
  calc
    _ = ∑ b : B, tail b := first
    _ = ∑ h ∈ Finset.range (i + 1),
        (∑ b : B, if valid b ∧ prev b = h then w b else 0) * block k h i := by
      simp_rw [regroup, Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      congr 1
      unfold endpointsBounded
      apply Finset.sum_congr rfl
      intro b _
      by_cases hm : Monotone b <;> by_cases h0 : b 0 = 0 <;>
        by_cases hz : (b (Fin.last k)).val = h <;> simp [valid, prev, w, hm, h0, hz]

private theorem endpoint_base (block : ℕ → ℕ → ℕ → ℝ) (N i : ℕ) :
    endpointsBounded block N 0 i = if i = 0 then 1 else 0 := by
  classical
  unfold endpointsBounded
  let z : Fin 1 → Fin (N + 1) := fun _ => 0
  rw [Finset.sum_eq_single z]
  · have hm : Monotone z := fun _ _ _ => le_rfl
    simp [z, hm, eq_comm (a := 0)]
  · intro b _ hne
    have hn : (b 0).val ≠ 0 := by
      intro hz
      apply hne
      funext j
      have hj : j = 0 := Subsingleton.elim _ _
      rw [hj]
      exact Fin.ext hz
    simp [hn]
  · simp

private theorem all_bounded (block : ℕ → ℕ → ℕ → ℝ) (N k i : ℕ) (hi : i ≤ N) :
    blockStep block k i = endpointsBounded block N k i := by
  induction k generalizing i with
  | zero => rw [blockStep, endpoint_base]
  | succ k ih =>
    rw [blockStep, endpoint_last_step block hi]
    apply Finset.sum_congr rfl
    intro h hh
    have hn := Finset.mem_range.mp hh
    rw [ih h (by omega)]

theorem endpoint_sum_exact (block : ℕ → ℕ → ℕ → ℝ) (k n : ℕ) :
    blockStep block k n = endpointSum block k n := by
  classical
  rw [all_bounded block n k n le_rfl]
  unfold endpointSum endpointsBounded
  rw [Finset.sum_filter]

theorem concatenate_blocks [DecidableEq A] (M : ℕ → Model T A) (P : ℕ → Prior m)
    (cs : List (Column m A)) (k : ℕ) :
    let score := fun j h i => marginal (M j) (P j) ((cs.take i).drop h)
    blockStep score k cs.length = endpointSum score k cs.length := by
  exact endpoint_sum_exact _ _ _

private theorem gamma_integrable_density {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (g : ℝ → ℝ) :
    Integrable g (gammaMeasure a b) ↔ Integrable (fun x => gammaPDFReal a b x * g x) := by
  have hm : Measurable (gammaPDF a b) := (measurable_gammaPDFReal a b).ennreal_ofReal
  have ht : ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF a b x < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [gammaMeasure, integrable_withDensity_iff_integrable_smul' hm ht]
  simp only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hb _), smul_eq_mul]

theorem gamma_power_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    Integrable (fun x => x ^ k) (gammaMeasure a b) := by
  have hpos : 0 < a + (k : ℝ) := by positivity
  let _ : IsProbabilityMeasure (gammaMeasure (a + (k : ℝ)) b) :=
    isProbabilityMeasure_gammaMeasure hpos hb
  have h : Integrable (fun _ : ℝ => (1 : ℝ)) (gammaMeasure (a + (k : ℝ)) b) :=
    integrable_const _
  rw [gamma_integrable_density hpos hb] at h
  have base : Integrable (gammaPDFReal (a + (k : ℝ)) b) := by simpa using h
  rw [gamma_integrable_density ha hb]
  have eq : (fun x => (rising a k / b ^ k) * gammaPDFReal (a + (k : ℝ)) b x) =ᵐ[volume]
      fun x => gammaPDFReal a b x * x ^ k := by
    have al : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [al] with x hx
    by_cases hp : 0 < x
    · rw [← gamma_moment_density a b x ha hb hp k, mul_comm]
    · have hn : ¬ 0 ≤ x := by linarith [lt_of_le_of_ne (not_lt.mp hp) hx]
      simp [gammaPDFReal, hn]
  exact (base.const_mul _).congr eq

theorem transform_expectation (M : Model T A) (P : Prior m) (v : Fin m)
    (H : Polynomial ℝ) (x : ℝ) :
    (transform M P v H).eval x =
      ∫ r, H.eval (arrival M v * r + transfer M v * x)
        ∂gammaMeasure (P.shape v) (P.rate v + visible M v) := by
  let a := P.shape v
  let b := P.rate v + visible M v
  have ha : 0 < a := P.shape_pos v
  have hb : 0 < b := add_pos_of_pos_of_nonneg (P.rate_pos v) (visible_nonneg M v)
  let coeffAt (k j : ℕ) :=
    H.coeff k * (k.choose j : ℝ) * transfer M v ^ j * x ^ j * arrival M v ^ (k - j)
  have expand (r : ℝ) :
      H.eval (arrival M v * r + transfer M v * x) =
        ∑ k ∈ H.support, ∑ j ∈ Finset.range (k + 1), coeffAt k j * r ^ (k - j) := by
    rw [Polynomial.eval_eq_sum]
    unfold Polynomial.sum
    apply Finset.sum_congr rfl
    intro k _
    change H.coeff k * (arrival M v * r + transfer M v * x) ^ k = _
    rw [add_comm (arrival M v * r), add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [coeffAt, mul_pow]
    ring
  have integ (k j : ℕ) : Integrable (fun r => coeffAt k j * r ^ (k - j))
        (gammaMeasure a b) := (gamma_power_integrable ha hb _).const_mul _
  simp_rw [expand]
  rw [integral_finsetSum H.support (fun k _ =>
    integrable_finsetSum (Finset.range (k + 1)) (fun j _ => integ k j))]
  have row (k : ℕ) :
      (∫ r, ∑ j ∈ Finset.range (k + 1), coeffAt k j * r ^ (k - j) ∂gammaMeasure a b) =
        ∑ j ∈ Finset.range (k + 1),
          ∫ r, coeffAt k j * r ^ (k - j) ∂gammaMeasure a b :=
    integral_finsetSum _ (fun j _ => integ k j)
  simp_rw [row, integral_const_mul, gamma_power_integral ha hb]
  simp only [transform, Polynomial.eval_finsetSum, Polynomial.eval_monomial, shiftedMoment]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro j _
  unfold coeffAt a b
  ring

end
end GammaCoxPIP
