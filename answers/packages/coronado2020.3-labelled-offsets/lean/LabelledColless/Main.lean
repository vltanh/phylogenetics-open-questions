module

public import LabelledColless.Defs

@[expose] public noncomputable section

namespace LabelledColless
open Polynomial Finset

def gain (n : ℕ) : ℚ := 2^n - 2

private theorem gain_ne {n : ℕ} (hn : n ≠ 1) : gain n ≠ 0 := by
  rcases n with _ | n
  · norm_num [gain]
  · have h : (2 : ℚ)^2 ≤ 2^(n+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num [gain] at h ⊢
    linarith

/-- Dilation of the slot variable, with the two one-sided placements removed. -/
def dilation : BPoly →+ BPoly where
  toFun p := p.comp (2*X) - 2*p
  map_zero' := by simp
  map_add' p q := by simp [add_comp, mul_add, add_sub_add_comm]

private theorem coeff_comp_double (p : BPoly) (n : ℕ) :
    (p.comp (2*X)).coeff n = (2 : Polynomial ℚ)^n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial i a =>
    have h2 : (2 : BPoly) = C (2 : Polynomial ℚ) := (map_ofNat (C : Polynomial ℚ →+* BPoly) 2).symm
    rw [monomial_comp, mul_pow, h2, ← map_pow, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow,
      coeff_monomial_apply]
    by_cases h : n = i
    · subst i
      simp [mul_comm]
    · simp [h, Ne.symm h]

private theorem coeff_dilation (p : BPoly) (n : ℕ) :
    (dilation p).coeff n = C (gain n) * p.coeff n := by
  have h2 : (2 : BPoly) = C (2 : Polynomial ℚ) := (map_ofNat (C : Polynomial ℚ →+* BPoly) 2).symm
  change (p.comp (2*X) - 2*p).coeff n = _
  rw [coeff_sub, coeff_comp_double, h2, coeff_C_mul]
  rw [gain, map_sub, map_pow, map_ofNat, sub_mul]

private theorem dilation_monomial (i : ℕ) (a : Polynomial ℚ) :
    dilation (monomial i a) = monomial i (C (gain i) * a) := by
  ext n
  rw [coeff_dilation, coeff_monomial_apply, coeff_monomial_apply]
  split <;> simp_all

/-- Coefficientwise inversion, with the free linear term fixed at the one-slot boundary. -/
def invertDilation (rhs : BPoly) : BPoly :=
  ∑ i ∈ rhs.support,
    let v := C (gain i)⁻¹ * rhs.coeff i
    monomial i v - monomial 1 v

theorem invert_boundary (rhs : BPoly) : specAt (invertDilation rhs) 1 = 0 := by
  unfold specAt invertDilation
  change evalRingHom (C (1 : ℚ)) (∑ i ∈ rhs.support, _) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  simp [eval_monomial]

theorem invert_constant (rhs : BPoly) (h0 : rhs.coeff 0 = 0) :
    (invertDilation rhs).coeff 0 = 0 := by
  unfold invertDilation
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  have hne : i ≠ 0 := by
    rintro rfl
    exact (mem_support_iff.mp hi) h0
  simp [hne]

theorem invert_eq (rhs : BPoly) (h1 : rhs.coeff 1 = 0) :
    dilation (invertDilation rhs) = rhs := by
  unfold invertDilation
  rw [map_sum]
  calc
    _ = ∑ i ∈ rhs.support, monomial i (rhs.coeff i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne : i ≠ 1 := by
        rintro rfl
        exact (mem_support_iff.mp hi) h1
      simp only [map_sub, dilation_monomial]
      have zero : gain 1 = 0 := by norm_num [gain]
      rw [zero, map_zero, zero_mul, monomial_zero_right, sub_zero, ← mul_assoc, ← map_mul]
      simp [gain_ne hne]
    _ = rhs := rhs.as_sum_support.symm

theorem dilation_injective_at_one {p q : BPoly}
    (h : dilation p = dilation q) (hp : specAt p 1 = 0) (hq : specAt q 1 = 0) : p = q := by
  have hz : dilation (p-q) = 0 := by rw [map_sub, h, sub_self]
  have hm : p-q = monomial 1 ((p-q).coeff 1) := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    by_cases hi : i = 1
    · simp [hi]
    · rw [coeff_monomial_of_ne _ hi]
      have hc : C (gain i) * (p-q).coeff i = 0 := by rw [← coeff_dilation, hz, coeff_zero]
      exact (mul_eq_zero.mp hc).resolve_left (C_ne_zero.mpr (gain_ne hi))
  have he : specAt (p-q) 1 = 0 := by
    change (p-q).eval (C 1) = 0
    rw [eval_sub, show p.eval (C 1) = 0 from hp, show q.eval (C 1) = 0 from hq, sub_self]
  rw [hm, specAt, eval_monomial] at he
  simp at he
  exact sub_eq_zero.mp (by simpa [he] using hm)

def buildPolynomials (s : ℕ) (previous : ∀ a, a < s → BPoly) : BPoly :=
  if s = 0 then 1 else if s = 1 then X else
    invertDilation (∑ a ∈ (Finset.Ico 1 s).attach,
      let ha := Finset.mem_Ico.mp a.property
      C (X ^ extra a.val (s-a.val)) * previous a.val ha.2 *
        previous (s-a.val) (by have := ha.1; omega))

/-- Construct the sequence by inverting the slot dilation at each offset. -/
def slotPoly (s : ℕ) : BPoly := Nat.strongRecOn s buildPolynomials

@[simp] theorem slotPoly_zero : slotPoly 0 = 1 := by
  rw [slotPoly, Nat.strongRecOn_eq]
  simp [buildPolynomials]

@[simp] theorem slotPoly_one : slotPoly 1 = X := by
  rw [slotPoly, Nat.strongRecOn_eq]
  simp [buildPolynomials]

theorem slotPoly_eq (s : ℕ) (hs : 2 ≤ s) :
    slotPoly s = invertDilation (addRHS slotPoly s) := by
  conv_lhs => unfold slotPoly; rw [Nat.strongRecOn_eq]
  unfold buildPolynomials
  simp only [ite_eq_right (show s ≠ 0 by omega), ite_eq_right (show s ≠ 1 by omega)]
  unfold addRHS
  apply congrArg invertDilation
  exact Finset.sum_attach (Finset.Ico 1 s)
    (fun a : ℕ => C (X ^ extra a (s-a)) * slotPoly a * slotPoly (s-a))

private theorem rhs_dvd (P : ℕ → BPoly) (s : ℕ)
    (constant : ∀ a, 0 < a → a < s → (P a).coeff 0 = 0) :
    (X : BPoly)^2 ∣ addRHS P s := by
  unfold addRHS
  apply Finset.dvd_sum
  intro a haa
  have ha := Finset.mem_Ico.mp haa
  obtain ⟨A, hA⟩ := X_dvd_iff.mpr (constant a (by omega) ha.2)
  obtain ⟨B, hB⟩ := X_dvd_iff.mpr (constant (s-a) (by omega) (by omega))
  refine ⟨C (X ^ extra a (s-a)) * A * B, ?_⟩
  rw [hA, hB]
  ring

theorem slotPoly_constant (s : ℕ) (hs : 0 < s) : (slotPoly s).coeff 0 = 0 := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases h : s = 1
    · simp [h]
    · rw [slotPoly_eq s (by omega)]
      apply invert_constant
      exact X_pow_dvd_iff.mp (rhs_dvd slotPoly s (fun a hp ha => ih a ha hp)) 0 (by decide)

/-- The constructed polynomials meet both initial cases and the functional recurrence. -/
theorem slotPoly_good : goodPolys slotPoly := by
  refine ⟨slotPoly_zero, slotPoly_one, ?_⟩
  intro s hs
  conv_lhs => rw [slotPoly_eq s hs]
  refine ⟨invert_boundary _, ?_⟩
  change dilation (slotPoly s) = addRHS slotPoly s
  rw [slotPoly_eq s hs]
  apply invert_eq
  exact X_pow_dvd_iff.mp (rhs_dvd slotPoly s (fun a ha _ => slotPoly_constant a ha)) 1 (by decide)

theorem uniquePolynomials : ∃! P : ℕ → BPoly, goodPolys P := by
  refine ⟨slotPoly, slotPoly_good, ?_⟩
  intro P good
  funext s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases s with _ | _ | s
    · exact good.1.trans slotPoly_zero.symm
    · exact good.2.1.trans slotPoly_one.symm
    have hs : 2 ≤ s+2 := by omega
    obtain ⟨hp, hrp⟩ := good.2.2 (s+2) hs
    obtain ⟨hq, hrq⟩ := slotPoly_good.2.2 (s+2) hs
    apply dilation_injective_at_one _ hp hq
    change (P (s+2)).comp (2*X) - 2*P (s+2) =
      (slotPoly (s+2)).comp (2*X) - 2*slotPoly (s+2)
    rw [hrp, hrq, addRHS, addRHS]
    apply Finset.sum_congr rfl
    intro a haa
    have ha := Finset.mem_Ico.mp haa
    rw [ih a ha.2, ih (s+2-a) (by omega)]

private theorem invert_degree (rhs : BPoly) (n : ℕ) (hn : 1 ≤ n)
    (hd : rhs.natDegree ≤ n) : (invertDilation rhs).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  unfold invertDilation
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  have him : i ≤ n := (le_natDegree_of_mem_supp i hi).trans hd
  simp [show i ≠ j by omega, show 1 ≠ j by omega]

/-- Inverting the recurrence preserves the bound of one degree for each mark. -/
theorem offset_degree (P : ℕ → BPoly) (good : goodPolys P) (s : ℕ) :
    (P s).natDegree ≤ s := by
  have hP : P = slotPoly := uniquePolynomials.unique good slotPoly_good
  subst P
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases s with _ | _ | s
    · simp
    · simp
    rw [slotPoly_eq _ (by omega : 2 ≤ s+2)]
    apply invert_degree _ _ (by omega)
    unfold addRHS
    apply natDegree_sum_le_of_forall_le
    intro a haa
    have ha := Finset.mem_Ico.mp haa
    have hl := ih a ha.2
    have hr := ih (s+2-a) (by omega)
    calc
      _ ≤ (C (X ^ extra a (s+2-a)) * slotPoly a).natDegree + (slotPoly (s+2-a)).natDegree :=
        natDegree_mul_le
      _ ≤ a+(s+2-a) := add_le_add ((natDegree_C_mul_le _ _).trans hl) hr
      _ = s+2 := by omega

private theorem eval_double (P : ℕ → BPoly) (good : goodPolys P) (s : ℕ) (hs : 2 ≤ s)
    (x : ℚ) : specAt (P s) (2*x) = 2*specAt (P s) x +
      ∑ a ∈ Ico 1 s, X ^ extra a (s-a) * specAt (P a) x * specAt (P (s-a)) x := by
  have he := congrArg (fun f : BPoly => f.eval (C x)) (good.2.2 s hs).2
  simp only [eval_sub, eval_mul, eval_comp, eval_ofNat, eval_X, addRHS, eval_finsetSum,
    eval_C] at he
  have hh : (2 : Polynomial ℚ) * C x = C (2*x) := by rw [map_mul, map_ofNat]
  rw [hh] at he
  exact sub_eq_iff_eq_add'.mp he

/-- Evaluation at a dyadic slot count agrees coefficientwise with the height recursion. -/
theorem slotSpectrum_eval (P : ℕ → BPoly) (good : goodPolys P) (s h : ℕ) :
    specAt (P s) (2^h) = slotSpectrum h s := by
  induction h generalizing s with
  | zero =>
    rcases s with _ | _ | s
    · simp [good.1, slotSpectrum, specAt]
    · simp [good.2.1, slotSpectrum, specAt]
    · simpa [slotSpectrum] using (good.2.2 (s+2) (by omega)).1
  | succ h ih =>
    rcases s with _ | _ | s
    · simp [good.1, slotSpectrum, specAt]
    · simp [good.2.1, slotSpectrum, specAt]
    · rw [pow_succ', eval_double P good _ (by omega), slotSpectrum]
      simp only [ih]

/-- Impossible offsets have zero mass in the height recursion. -/
theorem slotSpectrum_outside (h s : ℕ) (hs : 2^h < s) : slotSpectrum h s = 0 := by
  induction h generalizing s with
  | zero => simpa [slotSpectrum] using hs
  | succ h ih =>
    have ht : 1 ≤ (2 : ℕ)^h := Nat.one_le_two_pow
    rw [pow_succ] at hs
    rcases s with _ | _ | s
    · omega
    · omega
    rw [slotSpectrum, ih (s+2) (by omega), mul_zero, zero_add]
    apply Finset.sum_eq_zero
    intro a ha
    have haa := Finset.mem_Ico.mp ha
    by_cases hl : 2^h < a
    · rw [ih a hl, mul_zero, zero_mul]
    · rw [ih (s+2-a) (by omega), mul_zero]

/-- The exact chance of a repeated slot is bounded by the sum over pairs. -/
theorem collision_bound (x s : ℕ) (hx : 0 < x) (hs : s ≤ x) :
    1 - (x.descFactorial s : ℚ)/(x : ℚ)^s ≤ (s.choose 2 : ℚ)/(x : ℚ) := by
  have hxr : 0 < (x : ℚ) := by exact_mod_cast hx
  induction s with
  | zero => simp
  | succ s ih =>
    have hs' : s ≤ x := by omega
    have bound := ih hs'
    have ratio : (x.descFactorial s : ℚ)/(x : ℚ)^s ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      rw [one_mul]
      exact_mod_cast Nat.descFactorial_le_pow x s
    have split : (x.descFactorial (s+1) : ℚ)/(x : ℚ)^(s+1) =
        (x.descFactorial s : ℚ)/(x : ℚ)^s * (1 - (s : ℚ)/(x : ℚ)) := by
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hs', pow_succ]
      field_simp
    have product := mul_le_mul_of_nonneg_right ratio
      (show 0 ≤ (s : ℚ)/(x : ℚ) by positivity)
    rw [split, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_div, mul_sub, mul_one]
    linarith

/-- The variation distance from one mixture component is at most the other component's mass. -/
theorem variation_bound (D : Finset ℕ) (p q mix : ℕ → ℚ) (w : ℚ)
    (hw : w ≤ 1) (hp : ∀ d ∈ D, 0 ≤ p d) (hq : ∀ d ∈ D, 0 ≤ q d)
    (totalP : ∑ d ∈ D, p d = 1) (totalQ : ∑ d ∈ D, q d = 1)
    (hm : ∀ d ∈ D, mix d = w * p d + (1-w) * q d) :
    (∑ d ∈ D, |p d - mix d|)/2 ≤ 1-w := by
  have nonneg : 0 ≤ 1-w := sub_nonneg.mpr hw
  have each (d : ℕ) (hd : d ∈ D) : |p d-mix d| ≤ (1-w)*(p d+q d) := by
    rw [hm d hd, show p d - (w*p d + (1-w)*q d) = (1-w)*(p d-q d) by ring,
      abs_mul, abs_of_nonneg nonneg]
    apply mul_le_mul_of_nonneg_left _ nonneg
    rw [abs_le]
    constructor <;> linarith [hp d hd, hq d hd]
  have bound := Finset.sum_le_sum (fun d hd => each d hd)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, totalP, totalQ] at bound
  linarith

/-- The finite approximation bound follows from the distinct-prefix mixture identity. -/
theorem approximation (P : ℕ → BPoly) (h s : ℕ) (fits : s ≤ 2^h)
    (collision : ℕ → ℚ)
    (collision_nonneg : ∀ d ∈ Finset.range (bitsum s+1), 0 ≤ collision d)
    (finite_total : ∑ d ∈ Finset.range (bitsum s+1), finiteMass h s d = 1)
    (collision_total : ∑ d ∈ Finset.range (bitsum s+1), collision d = 1)
    (mix : ∀ d ∈ Finset.range (bitsum s+1), density P s d =
      (((2^h : ℕ).descFactorial s : ℚ)/(2^h : ℚ)^s) * finiteMass h s d +
      (1 - ((2^h : ℕ).descFactorial s : ℚ)/(2^h : ℚ)^s) * collision d) :
    tv P h s ≤ 1 - ((2^h : ℕ).descFactorial s : ℚ)/(2^h : ℚ)^s ∧
      1 - ((2^h : ℕ).descFactorial s : ℚ)/(2^h : ℚ)^s ≤ (s.choose 2 : ℚ)/2^h := by
  have hn : 0 < (2 : ℕ)^h := by positivity
  have leOne : ((2^h : ℕ).descFactorial s : ℚ)/(2^h : ℚ)^s ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact_mod_cast Nat.descFactorial_le_pow (2^h) s
  have finite_nonneg (d : ℕ) (_ : d ∈ Finset.range (bitsum s+1)) : 0 ≤ finiteMass h s d := by
    unfold finiteMass
    positivity
  constructor
  · exact variation_bound _ _ _ _ _ leOne finite_nonneg collision_nonneg finite_total collision_total mix
  · simpa using collision_bound (2^h) s hn fits

private theorem extra_one_one : extra 1 1 = 0 := by decide +kernel
private theorem extra_one_three : extra 1 3 = 1 := by decide +kernel
private theorem extra_two_two : extra 2 2 = 0 := by decide +kernel
private theorem extra_three_one : extra 3 1 = 1 := by decide +kernel

private theorem spectrum_one (h : ℕ) : slotSpectrum h 1 = C (2^h) := by
  cases h <;> simp [slotSpectrum]

private theorem spectrum_two (h : ℕ) :
    (slotSpectrum h 2).eval 0 = (2 : ℚ)^h * ((2 : ℚ)^h-1) / 2 := by
  induction h with
  | zero => norm_num [slotSpectrum]
  | succ h ih =>
    rw [slotSpectrum, show Ico 1 2 = {1} by decide]
    simp only [Finset.sum_singleton, eval_add, eval_mul, eval_ofNat, extra_one_one,
      show 2-1=1 by decide, pow_zero, one_mul, spectrum_one, eval_C, ih, pow_succ]
    ring

/-- The exact quartic coefficient of zero half-excess at offset four. -/
theorem offsetFour_count (h : ℕ) :
    (slotSpectrum h 4).coeff 0 = (2 : ℚ)^h * ((2 : ℚ)^h-1) * ((2 : ℚ)^h-2) * (3*(2 : ℚ)^h-5)/168 := by
  rw [coeff_zero_eq_eval_zero]
  induction h with
  | zero => norm_num [slotSpectrum]
  | succ h ih =>
    have ico : Ico 1 4 = {1, 2, 3} := by decide
    change (2 * slotSpectrum h 4 + ∑ a ∈ Ico 1 4,
      X ^ extra a (4-a) * slotSpectrum h a * slotSpectrum h (4-a)).eval 0 = _
    rw [ico, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [eval_add, eval_mul, eval_ofNat, show 4-1 = 3 by decide, show 4-2=2 by decide,
      show 4-3=1 by decide, extra_one_three, extra_two_two, extra_three_one, pow_zero,
      eval_X, one_mul, zero_mul, zero_add, add_zero, ih, spectrum_two, pow_succ]
    ring

/-- The height correction at offset four, conditional on the tree-to-slot spectrum identity. -/
theorem offsetFour_finite (h : ℕ) (fits : 2 ≤ h)
    (band : (planeBand (2^h+4) 0 : ℚ) = (slotSpectrum h 4).coeff 0) :
    finiteMass h 4 0 = 3/7 + 4/(7*((2:ℚ)^h-3)) := by
  let x : ℕ := 2^h
  have hx : 4 ≤ x := by simpa [x] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) fits
  have hxr : (4 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx
  have hchoose : 24 * (x.choose 4 : ℚ) = (x : ℚ)*((x : ℚ)-1)*((x : ℚ)-2)*((x : ℚ)-3) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose x 4
    repeat rw [Nat.descFactorial_succ] at h
    simp only [Nat.descFactorial_zero, mul_one] at h
    have hcast : (((x-3)*(x-2)*(x-1)*x : ℕ) : ℚ) = 24 * (x.choose 4 : ℚ) := by
      exact_mod_cast (show (x-3)*(x-2)*(x-1)*x = 24 * x.choose 4 by
        simp only [Nat.sub_zero] at h
        norm_num at h
        simpa only [mul_assoc] using h)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ x),
      Nat.cast_sub (by omega : 2 ≤ x), Nat.cast_sub (by omega : 1 ≤ x)] at hcast
    norm_num at hcast
    linarith only [hcast, show ((x : ℚ)-3)*((x : ℚ)-2)*((x : ℚ)-1)*(x : ℚ) =
      (x : ℚ)*((x : ℚ)-1)*((x : ℚ)-2)*((x : ℚ)-3) by ring]
  have p : ((2:ℚ)^h : ℚ) = (x : ℚ) := by norm_cast
  unfold finiteMass
  rw [band, offsetFour_count, p]
  change (x : ℚ) * ((x : ℚ) - 1) * ((x : ℚ) - 2) * (3 * (x : ℚ) - 5) /
    168 / ↑(x.choose 4) = _
  have q : (x.choose 4 : ℚ) = (x : ℚ)*((x : ℚ)-1)*((x : ℚ)-2)*((x : ℚ)-3)/24 := by
    linarith [hchoose]
  rw [q]
  have n0 : (x : ℚ) ≠ 0 := by linarith
  have n1 : (x : ℚ)-1 ≠ 0 := by linarith
  have n2 : (x : ℚ)-2 ≠ 0 := by linarith
  have n3 : (x : ℚ)-3 ≠ 0 := by linarith
  field_simp
  ring

private def quartic : Polynomial ℚ :=
  C (3/168) * X^4 - C (14/168) * X^3 + C (21/168) * X^2 - C (10/168) * X

private theorem offsetFour_polynomial (P : ℕ → BPoly) (good : goodPolys P) :
    (P 4).map (evalRingHom (0 : ℚ)) = quartic := by
  apply eq_of_infinite_eval_eq
  have hi : Set.Infinite (Set.range (fun h : ℕ => (2 : ℚ)^h)) :=
    Set.infinite_range_of_injective (pow_right_strictMono₀ (by norm_num : (1:ℚ) < 2)).injective
  apply hi.mono
  rintro _ ⟨h, rfl⟩
  change ((P 4).map (evalRingHom (0:ℚ))).eval ((2:ℚ)^h) = quartic.eval ((2:ℚ)^h)
  rw [map_evalRingHom_eval]
  change (specAt (P 4) ((2:ℚ)^h)).eval 0 = quartic.eval ((2:ℚ)^h)
  rw [slotSpectrum_eval P good 4 h, ← coeff_zero_eq_eval_zero, offsetFour_count]
  simp [quartic, eval_mul, eval_pow, eval_sub, eval_add, eval_C]
  ring

/-- Exact limiting and finite optimal masses at offset four. -/
theorem offsetFour (P : ℕ → BPoly) (good : goodPolys P) (h : ℕ) (fits : 2 ≤ h)
    (band : (planeBand (2^h+4) 0 : ℚ) = (slotSpectrum h 4).coeff 0) :
    density P 4 0 = 3/7 ∧ finiteMass h 4 0 = 3/7 + 4/(7*((2:ℚ)^h-3)) := by
  refine ⟨?_, offsetFour_finite h fits band⟩
  have hc := congrArg (fun f : Polynomial ℚ => f.coeff 4) (offsetFour_polynomial P good)
  simp only [coeff_map, coe_evalRingHom] at hc
  rw [density, coeff_zero_eq_eval_zero, hc]
  norm_num [quartic, coeff_sub, coeff_add, coeff_C_mul_X_pow, coeff_C_mul, coeff_X]

end LabelledColless
