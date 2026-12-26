module

public import DinucleotideChanges.Main

@[expose] public section

open scoped BigOperators Matrix.Norms.Operator
open NormedSpace

namespace DinucleotideChanges

/-- An element with cubic relation x³ = -x has exponential period 2π. -/
theorem exp_period_of_cube {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (x : A) (h : x ^ 3 = -x) :
    exp ((2 * Real.pi) • x) = 1 := by
  let f (u : ℝ) : A := 1 + Real.sin u • x + (1 - Real.cos u) • x ^ 2
  let g (u : ℝ) : A := f u * exp (u • (-x))
  have hcube : x ^ 2 * x = -x := by simpa only [pow_succ] using h
  have hf (u : ℝ) : HasDerivAt f (f u * x) u := by
    have hsin := (Real.hasDerivAt_sin u).smul_const x
    have hcos := ((hasDerivAt_const u (1 : ℝ)).sub (Real.hasDerivAt_cos u)).smul_const (x ^ 2)
    have hsum := ((hasDerivAt_const u (1 : A)).add hsin).add hcos
    convert hsum using 1
    dsimp [f]
    simp only [add_mul, one_mul, smul_mul_assoc, hcube, ← pow_two]
    rw [smul_neg, sub_smul, one_smul]
    simp
    abel
  have hg (u : ℝ) : HasDerivAt g 0 u := by
    have he := hasDerivAt_exp_smul_const' (-x) u
    have hp := (hf u).mul he
    convert hp using 1
    simp [← mul_assoc]
  have heq := is_const_of_deriv_eq_zero (fun u => (hg u).differentiableAt)
    (fun u => (hg u).deriv) (-(2 * Real.pi)) 0
  simpa [g, f, Real.sin_two_pi, Real.cos_two_pi, neg_smul, smul_neg] using heq

private theorem rc_sq : ∀ i, rc (rc i) = i := by decide +kernel

private theorem background_generator : IsGenerator background := by
  classical
  unfold background backgroundRates
  refine ⟨?_, ?_⟩
  · intro i j hne
    simp only [withDiagonal, ite_eq_right hne]
    split <;> norm_num
  · intro i
    let rate (j : Dinuc) : ℝ := if (orbit i ∧ ¬ orbit j) ∨ (¬ orbit i ∧ orbit j) then 1 else 0
    change (∑ j, if i = j then -(∑ k, if k = i then 0 else rate k) else rate j) = 0
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have heq : (∑ j ∈ Finset.univ.erase i, if i = j then
        -(∑ k, if k = i then 0 else rate k) else rate j) =
        ∑ k, if k = i then 0 else rate k := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      simp only [ite_true, add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hne, _⟩ := Finset.mem_erase.1 hj
      simp [hne, hne.symm]
    rw [heq]
    simp

private theorem cycle_rate_generator (next : Dinuc → Dinuc) :
    IsGenerator (cycleMatrix next - 1) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    simp only [Matrix.sub_apply, Matrix.one_apply, ite_eq_right hij, sub_zero, cycleMatrix]
    split <;> norm_num
  · intro i
    simp [Matrix.sub_apply, Finset.sum_sub_distrib, cycleMatrix, Matrix.one_apply]

private theorem background_strand : strandInvariant background := by
  classical
  intro i j
  have horbit : ∀ k, orbit (rc k) ↔ orbit k := by
    show ∀ k, (rc k = aa ∨ rc k = ac ∨ rc k = tt ∨ rc k = gt) ↔
      (k = aa ∨ k = ac ∨ k = tt ∨ k = gt)
    decide +kernel
  by_cases hij : i = j
  · subst j
    simp only [background, backgroundRates, withDiagonal, ite_true, neg_inj]
    apply Fintype.sum_equiv (show Function.Involutive rc from rc_sq).toPerm _ _
    intro k
    have hrc : k = rc i ↔ rc k = i := by
      constructor
      · intro h
        rw [h, rc_sq]
      · intro h
        rw [← rc_sq k, h]
    simp [Function.Involutive.toPerm, hrc, horbit]
  · have hne : rc i ≠ rc j := fun h => hij ((show Function.Involutive rc from rc_sq).injective h)
    simp [background, backgroundRates, withDiagonal, hij, hne, horbit]

private theorem matrix_cycle_strand (next : Dinuc → Dinuc) (h : ∀ i, next (rc i) = rc (next i)) :
    strandInvariant (cycleMatrix next - 1) := by
  have hi := (show Function.Involutive rc from rc_sq).injective
  intro i j
  simp [Matrix.sub_apply, Matrix.one_apply, cycleMatrix, h, hi.eq_iff]

private theorem cyclic_generator_valid (t : ℝ) (ht : 0 < t) (next : Dinuc → Dinuc)
    (h : ∀ i, next (rc i) = rc (next i)) :
    IsGenerator (cyclicGenerator t next) ∧ strandInvariant (cyclicGenerator t next) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    exact add_nonneg (background_generator.1 i j hij)
      (mul_nonneg (div_nonneg Real.pi_pos.le ht.le) ((cycle_rate_generator next).1 i j hij))
  · intro i
    unfold cyclicGenerator
    simp only [Matrix.add_apply, Matrix.smul_apply, Finset.sum_add_distrib, smul_eq_mul]
    rw [← Finset.mul_sum, background_generator.2 i]
    have hh := (cycle_rate_generator next).2 i
    rw [hh, mul_zero, add_zero]
  · intro i j
    unfold cyclicGenerator
    simp [Matrix.add_apply, Matrix.smul_apply, background_strand i j,
      matrix_cycle_strand next h i j]

private theorem cycle_generators_and_rates (t₀ : ℝ) (ht : 0 < t₀) :
    IsGenerator (cyclicGenerator t₀ nextCycle) ∧
    IsGenerator (cyclicGenerator t₀ previousCycle) ∧
    strandInvariant (cyclicGenerator t₀ nextCycle) ∧
    strandInvariant (cyclicGenerator t₀ previousCycle) ∧
    hamming ac tt = 2 ∧ 0 < cyclicGenerator t₀ nextCycle ac tt ∧
    cyclicGenerator t₀ previousCycle ac tt = 0 := by
  have hnext : ∀ i, nextCycle (rc i) = rc (nextCycle i) := by decide +kernel
  have hprev : ∀ i, previousCycle (rc i) = rc (previousCycle i) := by decide +kernel
  obtain ⟨hn, hns⟩ := cyclic_generator_valid t₀ ht nextCycle hnext
  obtain ⟨hp, hps⟩ := cyclic_generator_valid t₀ ht previousCycle hprev
  have hac : ac ≠ tt := by decide
  have hao : orbit ac := Or.inr (Or.inl rfl)
  have hto : orbit tt := Or.inr (Or.inr (Or.inl rfl))
  have hnx : nextCycle ac = tt := by decide
  have hpx : previousCycle ac ≠ tt := by decide
  refine ⟨hn, hp, hns, hps, by decide +kernel, ?_, ?_⟩
  · simpa [cyclicGenerator, background, backgroundRates, withDiagonal, hac, hao, hto, cycleMatrix,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, hnx]
      using div_pos Real.pi_pos ht
  · simp [cyclicGenerator, background, backgroundRates, withDiagonal, hac, hao, hto, cycleMatrix,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, hpx]

private abbrev integerCycle (next : Dinuc → Dinuc) : Matrix Dinuc Dinuc ℤ :=
  cycleMatrix next

private abbrev cycleRingCast : Matrix Dinuc Dinuc ℤ →+* Matrix Dinuc Dinuc ℝ :=
  (Int.castRingHom ℝ).mapMatrix

private theorem cast_cycle (next : Dinuc → Dinuc) :
    cycleRingCast (integerCycle next) = cycleMatrix next := by
  ext i j
  change (↑(integerCycle next i j) : ℝ) = cycleMatrix next i j
  simp [cycleMatrix]

private theorem cast_background :
    cycleRingCast (backgroundRates : Matrix Dinuc Dinuc ℤ) = background := by
  ext i j
  change (↑((backgroundRates : Matrix Dinuc Dinuc ℤ) i j) : ℝ) = background i j
  by_cases hij : i = j
  · subst j
    simp only [background, backgroundRates, withDiagonal, ite_true, Int.cast_neg,
      Int.cast_sum, Int.cast_ite, Int.cast_zero, Int.cast_one]
  · simp [background, backgroundRates, withDiagonal, hij]

private theorem integer_orientation :
    let c := integerCycle nextCycle
    let r := integerCycle previousCycle
    c * c = r * r ∧ c * r = 1 ∧ r * c = 1 := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.ext
    intro i j
    revert i j
    decide +kernel
  all_goals
    apply Matrix.ext
    intro i j
    rw [Matrix.one_apply]
    revert i j
    decide +kernel

private theorem integer_cycle_cube :
    let d := integerCycle nextCycle - integerCycle previousCycle
    d ^ 3 = -(4 : ℤ) • d := by
  let c := integerCycle nextCycle
  let r := integerCycle previousCycle
  have ⟨h₂, hcr, hrc⟩ := integer_orientation
  change c * c = r * r at h₂
  change c * r = 1 at hcr
  change r * c = 1 at hrc
  change (c - r)^3 = -(4 : ℤ) • (c - r)
  have hccr : c * c * r = c := by rw [Matrix.mul_assoc, hcr, mul_one]
  have hccc : c * c * c = r := by rw [h₂, Matrix.mul_assoc, hrc, mul_one]
  have hsquare : (c - r)^2 = c*c - c*r - r*c + r*r := by noncomm_ring
  rw [pow_succ, hsquare, hcr, hrc, ← h₂]
  simp only [add_mul, sub_mul, mul_sub, one_mul, hccr, hccc]
  abel

private theorem cycle_cube :
    let d : Matrix Dinuc Dinuc ℝ := cycleMatrix nextCycle - cycleMatrix previousCycle
    ((1 / 2 : ℝ) • d) ^ 3 = -((1 / 2 : ℝ) • d) := by
  let d : Matrix Dinuc Dinuc ℝ := cycleMatrix nextCycle - cycleMatrix previousCycle
  have hc := congrArg cycleRingCast integer_cycle_cube
  simp only [map_pow, map_sub, map_zsmul, cast_cycle] at hc
  change d ^ 3 = -(4 : ℤ) • d at hc
  have hd : d ^ 3 = -(4 : ℝ) • d := by
    rw [← Int.cast_smul_eq_zsmul ℝ] at hc
    exact_mod_cast hc
  change ((1 / 2 : ℝ) • d) ^ 3 = -((1 / 2 : ℝ) • d)
  rw [smul_pow, hd, smul_smul, ← neg_smul]
  norm_num

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem integer_background_commutes :
    let bg : Matrix Dinuc Dinuc ℤ := backgroundRates
    Commute bg (integerCycle nextCycle) ∧ Commute bg (integerCycle previousCycle) ∧
    Commute (integerCycle nextCycle) (integerCycle previousCycle) := by
  dsimp
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply Matrix.ext
    intro i j
    revert i j
    decide +kernel

private theorem cycle_generators_commute (t : ℝ) :
    Commute (cyclicGenerator t nextCycle) (cyclicGenerator t previousCycle) := by
  obtain ⟨hn, hp, hc⟩ := integer_background_commutes
  have hn' : Commute background (cycleMatrix nextCycle) := by
    simpa only [cast_background, cast_cycle] using hn.map cycleRingCast
  have hp' : Commute background (cycleMatrix previousCycle) := by
    simpa only [cast_background, cast_cycle] using hp.map cycleRingCast
  have hc' : Commute (cycleMatrix nextCycle : Matrix Dinuc Dinuc ℝ) (cycleMatrix previousCycle) := by
    simpa only [cast_cycle] using hc.map cycleRingCast
  let scale := Real.pi / t
  have h₁ := (hn'.sub_right (Commute.one_right background)).smul_right scale
  have h₂ := (hp'.sub_right (Commute.one_right background)).smul_right scale
  have h₃ := ((hc'.sub_right (Commute.one_right _)).sub_left (Commute.one_left _))
    |>.smul_left scale |>.smul_right scale
  exact ((Commute.refl background).add_right h₂).add_left (h₁.symm.add_right h₃)

private theorem cycle_equal_one_period (t : ℝ) (ht : 0 < t) :
    expMat (t • cyclicGenerator t nextCycle) = expMat (t • cyclicGenerator t previousCycle) := by
  let a := t • cyclicGenerator t nextCycle
  let b := t • cyclicGenerator t previousCycle
  have hcom : Commute b (a - b) := by
    exact ((cycle_generators_commute t).symm.smul_left t |>.smul_right t).sub_right (Commute.refl b)
  have heq : a - b =
      (2 * Real.pi) • ((1 / 2 : ℝ) •
        (cycleMatrix nextCycle - cycleMatrix previousCycle : Matrix Dinuc Dinuc ℝ)) := by
    dsimp [a, b, cyclicGenerator]
    simp only [smul_add, smul_smul, smul_sub]
    rw [show t * (Real.pi / t) = Real.pi by field_simp [ht.ne'],
      show (2 * Real.pi) * (1 / 2) = Real.pi by ring]
    abel
  have hs : exp ((2 * Real.pi) • ((1 / 2 : ℝ) •
      (cycleMatrix nextCycle - cycleMatrix previousCycle : Matrix Dinuc Dinuc ℝ))) = 1 :=
    exp_period_of_cube _ cycle_cube
  change exp a = exp b
  calc
    exp a = exp (b + (a - b)) := by rw [show b + (a - b) = a by abel]
    _ = exp b := by rw [Matrix.exp_add_of_commute _ _ hcom, heq, hs, mul_one]

/-- Opposite cycles have the same commensurate transitions and different double rates. -/
theorem commensurate_double_alias (t₀ : ℝ) (ht : 0 < t₀) :
    IsGenerator (cyclicGenerator t₀ nextCycle) ∧
    IsGenerator (cyclicGenerator t₀ previousCycle) ∧
    strandInvariant (cyclicGenerator t₀ nextCycle) ∧
    strandInvariant (cyclicGenerator t₀ previousCycle) ∧
    (∀ n : ℕ, expMat (((n : ℝ) * t₀) • cyclicGenerator t₀ nextCycle) =
      expMat (((n : ℝ) * t₀) • cyclicGenerator t₀ previousCycle)) ∧
    hamming ac tt = 2 ∧ 0 < cyclicGenerator t₀ nextCycle ac tt ∧
    cyclicGenerator t₀ previousCycle ac tt = 0 := by
  obtain ⟨hn, hp, hns, hps, hh, hpos, hzero⟩ := cycle_generators_and_rates t₀ ht
  refine ⟨hn, hp, hns, hps, ?_, hh, hpos, hzero⟩
  intro n
  simp only [mul_smul, Nat.cast_smul_eq_nsmul ℝ n, expMat, Matrix.exp_nsmul]
  have h := cycle_equal_one_period t₀ ht
  simp only [expMat] at h
  rw [h]

end DinucleotideChanges
