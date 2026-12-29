import InversionMoments

open scoped BigOperators
open InversionMoments
namespace InversionMomentsChallenge

private theorem offset_cases {n p s : ℕ} (hp : p < n) (hs : s < n) :
    offset n p s = if s ≤ p then p - s else p + n - s := by
  unfold offset
  split_ifs with h
  · rw [show p+n-s = (p-s)+n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem offset_invol {n p s : ℕ} (hp : p < n) (hs : s < n) :
    offset n p (offset n p s) = s := by
  rw [offset_cases hp (show offset n p s < n from Nat.mod_lt _ (by omega)),
      offset_cases hp hs]
  split_ifs <;> omega

private noncomputable def wave (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private theorem wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp [wave, add_mul, Complex.exp_add]

private theorem wave_period {n : ℕ} (k j : ℕ) (hn : 0 < n) :
    wave (angle n k * (n * (j : ℝ))) = 1 := by
  have h : angle n k * (n * (j : ℝ)) = ((k * j : ℕ) : ℝ) * (2 * Real.pi) := by
    unfold angle
    push_cast
    have h0 : (n : ℝ) ≠ 0 := by positivity
    field_simp
  rw [h, wave, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  push_cast
  simpa only [Nat.cast_mul] using Complex.exp_nat_mul_two_pi_mul_I (k*j)

private theorem wave_mod {n : ℕ} (k a : ℕ) (hn : 0 < n) :
    wave (angle n k * ((a % n : ℕ) : ℝ)) = wave (angle n k * a) := by
  have h : (a : ℝ) = ((a % n : ℕ) : ℝ) + n * ((a / n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div a n).symm
  conv => rhs; rw [h, mul_add, wave_add, wave_period k _ hn, mul_one]

private def rotation (x : ℝ) (l j : ℕ) : ℝ := (l - 1 - 2 * (j : ℝ)) * x

private theorem moved {n p s l : ℕ} (k : ℕ) (hp : p < n) (hs : s < n)
    (hj : offset n p s < l) (b : Bool) :
    factor (angle n k) (invertPosition n p s l) (invertSign n p s l b) =
      -wave (rotation (angle n k) l (offset n p s)) * factor (angle n k) p b := by
  let j := offset n p s
  let x := angle n k
  have h0 : 0 < n := by omega
  have h1 : s + j = p ∨ s + j = p + n := by
    unfold j; rw [offset_cases hp hs]; split_ifs <;> omega
  have h2 : wave (x * ((s : ℝ) + j)) = wave (x * p) := by
    rw [← Nat.cast_add]
    rcases h1 with e | e
    · rw [e]
    · have ht := wave_period  k 1 h0
      simp only [Nat.cast_one, mul_one] at ht
      rw [e, Nat.cast_add, mul_add, wave_add, ht, mul_one]
  have h3 : phase x ((s + l - 1 - j) % n) = wave (rotation x l j) * phase x p := by
    change wave (angle n k * (((s + l - 1 - j) % n : ℕ) : ℝ)) = _ * wave (x * p)
    rw [wave_mod k _ h0, Nat.cast_sub (show j ≤ s+l-1 by unfold j; omega),
        Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_add]
    rw [show angle n k * (s + (l : ℝ) - 1 - j) =
           rotation x l j + x * ((s : ℝ) + j) by unfold rotation x; ring, wave_add, h2]
  unfold invertPosition invertSign
  simp only [hj, ↓reduceIte]
  cases b <;> simp [factor, show phase (angle n k) ((s + l - 1 - offset n p s) % n) =
    wave (rotation (angle n k) l (offset n p s)) * phase (angle n k) p from h3]

private theorem reflected (x : ℝ) (l : ℕ) :
    ∑ j ∈ Finset.range l, wave (rotation x l j) =
      ((∑ j ∈ Finset.range l, Real.cos (rotation x l j) : ℝ) : ℂ) := by
  have h (j : ℕ) (hj : j ∈ Finset.range l) :
      rotation x l (l - 1 - j) = -rotation x l j := by
    have hl := Finset.mem_range.mp hj
    unfold rotation
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have e := Finset.sum_range_reflect (fun i => wave (rotation x l i)) l
  have g : ∑ j ∈ Finset.range l, (wave (rotation x l j) + wave (rotation x l (l-1-j))) =
      2 * ((∑ j ∈ Finset.range l, Real.cos (rotation x l j) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [h j hj]
    simp only [wave, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
      Complex.sin_neg, Complex.ofReal_cos]
    ring
  rw [Finset.sum_add_distrib, e, ← two_mul] at g
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) g

theorem interval_character_average (n k length p : ℕ) (sign : Bool)
    (hn : 0 < n) (hLength : 1 ≤ length ∧ 2 * length ≤ n) (hp : p < n) :
    (∑ start ∈ Finset.range n,
      factor (angle n k) (invertPosition n p start length) (invertSign n p start length sign)) /
      (n : ℂ) =
    ((1 - kernel length (angle n k) / n : ℝ) : ℂ) * factor (angle n k) p sign := by
  let x := angle n k
  let f := factor x p sign
  let delta := fun j => (1 + wave (rotation x length j)) * f
  have per (s : ℕ) (hs : s ∈ Finset.range n) :
      factor x (invertPosition n p s length) (invertSign n p s length sign) =
        f - (if offset n p s < length then delta (offset n p s) else 0) := by
    by_cases h : offset n p s < length
    · simp only [h, ↓reduceIte]
      rw [show factor x (invertPosition n p s length) (invertSign n p s length sign) =
        -wave (rotation x length (offset n p s)) * f from moved k hp (Finset.mem_range.mp hs) h sign]
      unfold delta
      ring
    · simp [invertPosition, invertSign, h, f]
  have perm : ∑ s ∈ Finset.range n, (if offset n p s < length then delta (offset n p s) else 0) =
      ∑ j ∈ Finset.range n, (if j < length then delta j else 0) := by
    refine Finset.sum_bij' (fun s _ => offset n p s) (fun j _ => offset n p j)
      (fun s _ => Finset.mem_range.mpr (Nat.mod_lt _ hn))
      (fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hn))
      (fun s h => offset_invol hp (Finset.mem_range.mp h))
      (fun j h => offset_invol hp (Finset.mem_range.mp h)) (fun _ _ => rfl)
  have cut : ∑ j ∈ Finset.range n, (if j < length then delta j else 0) =
      ∑ j ∈ Finset.range length, delta j := by
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have total : ∑ j ∈ Finset.range length, delta j = (kernel length x : ℂ) * f := by
    unfold delta
    rw [← Finset.sum_mul, Finset.sum_add_distrib, reflected, Finset.sum_const, Finset.card_range]
    simp [kernel, rotation]
  rw [Finset.sum_congr rfl per, Finset.sum_sub_distrib, perm, cut, total,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  change ((n:ℂ) * f - (kernel length x : ℂ) * f) / n =
    (1 - (kernel length x : ℂ) / n) * f
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

private theorem kernel_step (n : ℕ) (x : ℝ) :
    kernel (n+2) x = kernel n x + 2 + 2 * Real.cos ((n+1)*x) := by
  unfold kernel
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have inner : ∀ i : ℕ, ((n + 2 : ℕ) : ℝ) - 1 - 2 * ((i + 1 : ℕ) : ℝ) =
      (n : ℝ) - 1 - 2 * i := by intro i; push_cast; ring
  simp_rw [inner]
  push_cast
  rw [show ((n : ℝ) - 1 - 2 * n) * x = -((n+1) * x) by ring,
    Real.cos_neg, show ((n : ℝ) + 2 - 1 - 2 * 0) * x = (n+1)*x by ring]
  ring

private theorem kernel_orthogonal {L : ℕ} (theta v : Fin L → ℝ)
    (h : Matrix.vecMul v (design theta) = 0) :
    ∀ n : ℕ, n < L → ∑ i, v i * Real.cos (n * theta i) = 0 := by
  have hc (k : ℕ) (hk : k < L) : ∑ i, v i * kernel (k+1) (theta i) = 0 :=
    congrFun h ⟨k,hk⟩
  intro n hn
  have hv : ∑ i, v i = 0 := by
    have h1 := hc 0 (by omega)
    have ht (x : ℝ) : kernel 1 x = 2 := by norm_num [kernel]
    simp only [zero_add, ht, ← Finset.sum_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_right (by norm_num)
  cases n with
  | zero => simpa using hv
  | succ k =>
    have hp : ∑ i, v i * kernel k (theta i) = 0 := by
      cases k with
      | zero => simp [kernel]
      | succ j => exact hc j (by omega)
    have hh := hc (k+1) hn
    simp_rw [kernel_step, mul_add, mul_left_comm (v _) 2] at hh
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hp, ← Finset.sum_mul,
      hv, ← Finset.mul_sum] at hh
    push_cast
    linarith

private theorem cos_shift (n : ℕ) (x : ℝ) :
    Real.cos x * Real.cos (n * x) =
      (Real.cos (((n+1 : ℕ) : ℝ)*x) + Real.cos (((if n = 0 then 1 else n-1 : ℕ) : ℝ)*x)) / 2 := by
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one, Nat.cast_succ]
    rw [show ((k : ℝ)+1+1)*x = ((k : ℝ)+1)*x + x by ring, Real.cos_add]
    have h := Real.cos_sub (((k : ℝ)+1)*x) x
    rw [show ((k : ℝ)+1)*x-x = k*x by ring] at h
    rw [h]
    ring

/-- Products of cosine differences isolate each evaluation point. -/
private theorem isolate {L : ℕ} (theta v : Fin L → ℝ)
    (hc : ∀ n : ℕ, n < L → ∑ i, v i * Real.cos (n * theta i) = 0)
    (s : Finset (Fin L)) (n : ℕ) (hn : n + s.card < L) :
    ∑ i, v i * (∏ j ∈ s, (Real.cos (theta i) - Real.cos (theta j))) *
      Real.cos (n * theta i) = 0 := by
  induction s using Finset.induction_on generalizing n with
  | empty => simpa using hc n (by simpa using hn)
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hn
    let w := fun i => v i * ∏ j ∈ s, (Real.cos (theta i) - Real.cos (theta j))
    have hw (m : ℕ) (hm : m + s.card < L) :
        ∑ i, w i * Real.cos (m * theta i) = 0 := ih m hm
    calc
      _ = ∑ i, ((w i * Real.cos (((n+1 : ℕ) : ℝ) * theta i)
          + w i * Real.cos (((if n = 0 then 1 else n-1 : ℕ) : ℝ) * theta i)) / 2 -
          Real.cos (theta a) * (w i * Real.cos (n * theta i))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.prod_insert ha, ← mul_add, mul_div_assoc, ← cos_shift]
        unfold w
        ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
          ← Finset.mul_sum, hw _ (by omega), hw _ (by split_ifs <;> omega), hw _ (by omega)]
        ring

/-- Distinct cosine values suffice for invertibility of the exposure design. -/
theorem design_isUnit {L : ℕ} (theta : Fin L → ℝ)
    (hDistinct : Function.Injective (fun i => Real.cos (theta i))) :
    IsUnit (design theta) := by
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro u w he
  have hv : Matrix.vecMul (u - w) (design theta) = 0 := by
    rw [Matrix.sub_vecMul, sub_eq_zero]; exact he
  apply sub_eq_zero.mp
  ext i
  let s := Finset.univ.erase i
  have hs : 0 + s.card < L := by
    have hi := i.isLt
    simp [s, Finset.card_erase_of_mem]
    omega
  have hx := isolate theta (u - w) (kernel_orthogonal theta _ hv) s 0 hs
  rw [Finset.sum_eq_single i] at hx
  · simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at hx
    exact (mul_eq_zero.mp hx).resolve_right (Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun eq => (Finset.mem_erase.mp hj).1 (hDistinct eq).symm)
  · intro b _ hb
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩ : b ∈ s)
      (sub_self _), mul_zero, zero_mul]
  · simp

theorem exposure_identifiable (L : ℕ) (theta : Fin L → ℝ)
    (hDistinct : Function.Injective (fun i => Real.cos (theta i)))
    (eta zeta : Fin L → ℝ)
    (hMoments : ∀ k, expectedMoment (theta k) eta = expectedMoment (theta k) zeta) :
    eta = zeta := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr (design_isUnit theta hDistinct)
  ext k
  exact neg_injective (Real.exp_injective (hMoments k))

theorem logarithmic_recovery_bound (L : ℕ) (theta : Fin L → ℝ) (eta : Fin L → ℝ)
    (hEta : ∀ i, 0 ≤ eta i) (inverse : Matrix (Fin L) (Fin L) ℝ)
    (hInv : inverse * design theta = 1)
    (B epsilon floor : ℝ) (hB : rowBound inverse B) (hEpsilon : 0 ≤ epsilon)
    (hSmall : epsilon < Real.exp (-2 * pathHeight eta) / 2)
    (hFloor : 0 < floor ∧ floor ≤ Real.exp (-2 * pathHeight eta) / 2)
    (observed : Fin L → ℂ)
    (hClose : ∀ k, ‖observed k - (expectedMoment (theta k) eta : ℂ)‖ ≤ epsilon) :
    ∀ l : Fin L,
      |max 0 (∑ k : Fin L, inverse l k * clippedLog floor (observed k)) - eta l| ≤
        2 * Real.exp (2 * pathHeight eta) * B * epsilon := by
  let R := Real.exp (2 * pathHeight eta)
  let D := 2 * R * epsilon
  have hr : 0 < R := Real.exp_pos _
  have hd : 0 ≤ D := by unfold D; positivity
  have hlog (x y : ℝ) (hx : 0 < x) (hy : Real.exp (-2 * pathHeight eta) / 2 ≤ y)
      (hxy : x - y ≤ epsilon) : Real.log x - Real.log y ≤ D := by
    have py : 0 < y := lt_of_lt_of_le (by positivity) hy
    rw [← Real.log_div hx.ne' py.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx py)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ py]
    have hat : D * (Real.exp (-2 * pathHeight eta) / 2) = epsilon := by
      unfold D R
      rw [neg_mul,Real.exp_neg]
      field_simp
    linarith [mul_le_mul_of_nonneg_left hy hd]
  have bound (k : Fin L) : |clippedLog floor (observed k) - intensity (theta k) eta| ≤ D := by
    have hk (j : Fin L) : kernel (j.val + 1) (theta k) ≤ 2 * ((j.val + 1 : ℕ) : ℝ) := by
      unfold kernel
      have h := Finset.sum_le_sum (s := Finset.range (j.val + 1))
        (fun i _ => Real.cos_le_one ((((j.val + 1 : ℕ) : ℝ) - 1 - 2 * (i : ℝ)) * theta k))
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
      linarith
    have he : Real.exp (-2 * pathHeight eta) ≤ expectedMoment (theta k) eta := by
      apply Real.exp_le_exp.mpr
      rw [neg_mul, neg_le_neg_iff]
      unfold intensity pathHeight
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        (mul_le_mul_of_nonneg_right (hk j) (hEta j)).trans_eq (mul_assoc _ _ _)
    have hp : 0 < expectedMoment (theta k) eta := Real.exp_pos _
    have e := (abs_norm_sub_norm_le (observed k) (expectedMoment (theta k) eta : ℂ)).trans (hClose k)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at e
    have hw : Real.exp (-2 * pathHeight eta) / 2 ≤ ‖observed k‖ := by linarith [abs_le.mp e |>.1]
    have up := hlog _ _ (hFloor.1.trans_le (hFloor.2.trans hw)) (show
      Real.exp (-2 * pathHeight eta) / 2 ≤ expectedMoment (theta k) eta by linarith)
      (abs_le.mp e).2
    have lo := hlog _ _ hp hw (by linarith [abs_le.mp e |>.1])
    unfold expectedMoment at up lo
    rw [Real.log_exp] at up lo
    unfold clippedLog
    rw [max_eq_right (hFloor.2.trans hw)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  intro l
  have recover : ∑ k, inverse l k * intensity (theta k) eta = eta l := by
    change (inverse.mulVec ((design theta).mulVec eta)) l = _
    rw [Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]
  have hsum : |(∑ k, inverse l k * clippedLog floor (observed k)) - eta l| ≤
      2 * Real.exp (2 * pathHeight eta) * B * epsilon := by
    rw [← recover, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ k, |inverse l k| * D := Finset.sum_le_sum fun k _ => by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (bound k) (abs_nonneg _)
      _ = (∑ k, |inverse l k|) * D := (Finset.sum_mul _ _ _).symm
      _ ≤ B * D := mul_le_mul_of_nonneg_right (hB l) hd
      _ = _ := by unfold D R; ring
  rcases abs_le.mp hsum with ⟨low, high⟩
  rw [abs_le]
  constructor
  · linarith [le_max_right (0:ℝ) (∑ k, inverse l k * clippedLog floor (observed k))]
  · rw [sub_le_iff_le_add]
    exact max_le (by linarith [hEta l]) (sub_le_iff_le_add.mp high)

end InversionMomentsChallenge
