import PairwiseInformation.Conditional

noncomputable section
namespace PairwiseInformation
open scoped BigOperators

theorem likelihood_nonneg {p : Weights} (hp : Nonnegative p) (x : Counts) :
    0 ≤ likelihood p x := by
  rcases hp with ⟨ha, hb, hc, hd, he⟩
  unfold likelihood
  positivity

theorem mass_nonneg {p : Weights} (hp : Nonnegative p) (x : Counts) :
    0 ≤ mass p x :=
  mul_nonneg (multinomialCoefficient_pos x).le (likelihood_nonneg hp x)

theorem mass_cross_iff (p q : Weights) (x y : Counts) :
    mass p x * mass q y = mass q x * mass p y ↔
      likelihood p x * likelihood q y = likelihood q x * likelihood p y := by
  have hc := mul_ne_zero (multinomialCoefficient_pos x).ne'
    (multinomialCoefficient_pos y).ne'
  have hl : mass p x * mass q y =
      (multinomialCoefficient x * multinomialCoefficient y) *
        (likelihood p x * likelihood q y) := by unfold mass; ring
  have hr : mass q x * mass p y =
      (multinomialCoefficient x * multinomialCoefficient y) *
        (likelihood q x * likelihood p y) := by unfold mass; ring
  rw [hl, hr]
  constructor
  · exact mul_left_cancel₀ hc
  · intro h
    rw [h]

theorem mass_zero_of_fibre_sum_zero {p : Weights} (hp : Nonnegative p)
    (s : Summary) (x : Counts) (hx : x ∈ fibre s)
    (hzero : (∑ y ∈ fibre s, mass p y) = 0) : mass p x = 0 := by
  have hle := Finset.single_le_sum (fun y (_ : y ∈ fibre s) => mass_nonneg hp y) hx
  rw [hzero] at hle
  exact le_antisymm hle (mass_nonneg hp x)

/-- The algebraic cross-product criterion is exactly equality of the actual
conditional multinomial distributions wherever both models give the summary
positive probability. Zero-probability summaries impose no condition. -/
theorem cross_compatible_iff_conditional {p q : Weights}
    (hp : Nonnegative p) (hq : Nonnegative q) (n : ℕ) :
    CrossCompatibleAt p q n ↔
      ∀ s, s.n = n → ∀ x ∈ fibre s,
        0 < (∑ y ∈ fibre s, mass p y) →
        0 < (∑ y ∈ fibre s, mass q y) →
        conditional p s x = conditional q s x := by
  constructor
  · intro h s hsn x hx hpS hqS
    have hxS := (mem_fibre x s).mp hx
    have hsum : mass p x * (∑ y ∈ fibre s, mass q y) =
        mass q x * (∑ y ∈ fibre s, mass p y) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y hy
      apply (mass_cross_iff p q x y).mpr
      exact h x y (by rw [hxS]; exact hsn)
        (hxS.trans ((mem_fibre y s).mp hy).symm)
    exact (div_eq_div_iff hpS.ne' hqS.ne').mpr hsum
  · intro h x y hxn hxy
    let s := summary x
    have hx : x ∈ fibre s := (mem_fibre x s).mpr rfl
    have hy : y ∈ fibre s := (mem_fibre y s).mpr hxy.symm
    let P := ∑ z ∈ fibre s, mass p z
    let Q := ∑ z ∈ fibre s, mass q z
    apply (mass_cross_iff p q x y).mp
    by_cases hP : P = 0
    · rw [mass_zero_of_fibre_sum_zero hp s x hx hP,
        mass_zero_of_fibre_sum_zero hp s y hy hP, zero_mul, mul_zero]
    by_cases hQ : Q = 0
    · rw [mass_zero_of_fibre_sum_zero hq s x hx hQ,
        mass_zero_of_fibre_sum_zero hq s y hy hQ, zero_mul, mul_zero]
    have hPpos : 0 < P := lt_of_le_of_ne
      (Finset.sum_nonneg (fun z _ => mass_nonneg hp z)) (Ne.symm hP)
    have hQpos : 0 < Q := lt_of_le_of_ne
      (Finset.sum_nonneg (fun z _ => mass_nonneg hq z)) (Ne.symm hQ)
    have hxC := h s hxn x hx hPpos hQpos
    have hyC := h s hxn y hy hPpos hQpos
    have hxE : mass p x * Q = mass q x * P :=
      (div_eq_div_iff hP hQ).mp hxC
    have hyE : mass p y * Q = mass q y * P :=
      (div_eq_div_iff hP hQ).mp hyC
    apply mul_right_cancel₀ hQ
    calc
      (mass p x * mass q y) * Q = (mass p x * Q) * mass q y := by ring
      _ = (mass q x * P) * mass q y := by rw [hxE]
      _ = mass q x * (mass q y * P) := by ring
      _ = mass q x * (mass p y * Q) := by rw [← hyE]
      _ = (mass q x * mass p y) * Q := by ring

end PairwiseInformation
