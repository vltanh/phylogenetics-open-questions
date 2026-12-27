import PolytopeCalibration.Defs

set_option autoImplicit false

open scoped BigOperators
open Finset

namespace PolytopeCalibration

private theorem mass_mono {X : Type*} [Fintype X] (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (A B : X → Prop) (sets : ∀ x, A x → B x) : mass p A ≤ mass p B := by
  classical
  unfold mass
  apply sum_le_sum
  intro x _
  by_cases h : A x
  · simp [h, sets x h]
  · by_cases hb : B x <;> simp [h,hb,hp]

/-- The split-likelihood set excludes the true law with probability at most the error tolerance. -/
theorem evaluationCoverage {X : Type*} [Fintype X] (p q : X → ℝ) (δ : ℝ)
    (_hp : IsMass p) (hq : IsMass q) (hδ : 0 < δ) (_hδOne : δ < 1) :
    mass p (fun y => ¬ Retains p q δ y) ≤ δ := by
  classical
  calc
    mass p (fun y => ¬ Retains p q δ y) ≤ ∑ y, δ * q y := by
      unfold mass
      refine sum_le_sum fun y _ => ?_
      by_cases h : Retains p q δ y
      · simp [h, mul_nonneg hδ.le (hq.1 y)]
      · simpa [h] using (lt_of_not_ge h).le
    _ = δ := by rw [← mul_sum, hq.2, mul_one]

/-- Decoder and simultaneous interval errors lie outside the likelihood coverage event. -/
theorem reportCoverage {X A E : Type*} [Fintype X]
    (p q : X → ℝ) (δ : ℝ) (decoder : X → Option A) (truth : A)
    (posterior : E → ℝ) (lower upper : X → E → ℝ)
    (hp : IsMass p) (hq : IsMass q) (hδ : 0 < δ) (hδOne : δ < 1)
    (hReport : ∀ y, Retains p q δ y →
      (∀ a, decoder y = some a → a = truth) ∧
      (∀ e, lower y e ≤ posterior e ∧ posterior e ≤ upper y e)) :
    mass p (fun y => (∃ a, decoder y = some a ∧ a ≠ truth) ∨
      ∃ e, posterior e < lower y e ∨ upper y e < posterior e) ≤ δ := by
  refine (mass_mono p hp.1 _ (fun y => ¬ Retains p q δ y) ?_).trans
    (evaluationCoverage p q δ hp hq hδ hδOne)
  intro y error retains
  rcases error with ⟨a, select, bad⟩ | ⟨e, low | high⟩
  · exact bad ((hReport y retains).1 a select)
  · exact (not_lt_of_ge ((hReport y retains).2 e).1) low
  · exact (not_lt_of_ge ((hReport y retains).2 e).2) high

private theorem sample_nonneg {X : Type*} {n : ℕ} (p : X → ℝ) (hp : ∀ x, 0 ≤ p x)
    (y : Fin n → X) : 0 ≤ sampleMass p y := prod_nonneg fun _ _ => hp _

private theorem sample_affinity {X : Type*} [Fintype X] {n : ℕ} (p q : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) :
    (∑ y : Fin n → X, Real.sqrt (sampleMass p y * sampleMass q y)) = (affinity p q) ^ n := by
  classical
  unfold sampleMass affinity
  simp_rw [← prod_mul_distrib, Real.sqrt_prod univ (fun _ _ => mul_nonneg (hp _) (hq _))]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : X) => Real.sqrt (p x * q x))]
  simp

/-- A separated competitor survives only with the square-root likelihood-ratio bound. -/
theorem affinityExclusion {X : Type*} [Fintype X] (n : ℕ)
    (p alt : X → ℝ) (q : (Fin n → X) → ℝ) (δ π : ℝ)
    (hp : IsMass p) (ha : IsMass alt) (hδ : 0 < δ) (hπ : 0 < π)
    (hMixture : ∀ y, π * sampleMass p y ≤ q y) :
    mass (sampleMass (n := n) p) (Retains (sampleMass alt) q δ) ≤
      (Real.sqrt (δ * π))⁻¹ * (affinity p alt) ^ n := by
  classical
  let t := Real.sqrt (δ * π)
  have tp : 0 < t := Real.sqrt_pos.mpr (mul_pos hδ hπ)
  have sq : t ^ 2 = δ * π := Real.sq_sqrt (mul_pos hδ hπ).le
  have point (y : Fin n → X) :
      (if Retains (sampleMass alt) q δ y then sampleMass p y else 0) ≤
        t⁻¹ * Real.sqrt (sampleMass p y * sampleMass alt y) := by
    have pn := sample_nonneg p hp.1 y
    have an := sample_nonneg alt ha.1 y
    have product := mul_nonneg pn an
    split_ifs with keep
    · have spaced : δ * π * sampleMass p y ≤ sampleMass alt y := by
        simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left (hMixture y) hδ.le).trans keep
      rw [← div_eq_inv_mul]
      apply (le_div_iff₀ tp).mpr
      apply (sq_le_sq₀ (mul_nonneg pn tp.le) (Real.sqrt_nonneg _)).mp
      rw [mul_pow, sq, Real.sq_sqrt product]
      nlinarith [mul_le_mul_of_nonneg_left spaced pn]
    · exact mul_nonneg (inv_nonneg.mpr tp.le) (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ y, t⁻¹ * Real.sqrt (sampleMass p y * sampleMass alt y) := sum_le_sum fun y _ => point y
    _ = _ := by rw [← mul_sum, sample_affinity p alt hp.1 ha.1]

private theorem false_fraction_le_one {E H : Type*} (report : Finset E)
    (matched : H → E → Bool) (h : H) : falseFraction report matched h ≤ 1 := by
  classical
  unfold falseFraction
  by_cases zero : report.card = 0
  · simp [zero]
  · have card_pos : 0 < (report.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
    apply (div_le_iff₀ card_pos).mpr
    have count : (report.sum fun e => if matched h e then (0 : ℝ) else 1) ≤ ∑ _ ∈ report, (1 : ℝ) :=
      sum_le_sum fun e _ => by split <;> norm_num
    simpa using count

private theorem mean_false_fraction {E H : Type*} [Fintype H] (latent : H → ℝ)
    (hl : IsMass latent) (report : Finset E) (matched : H → E → Bool) :
    (∑ h, latent h * falseFraction report matched h) =
      (∑ e ∈ report, (1 - mass latent (fun h => matched h e = true))) / (report.card : ℝ) := by
  classical
  unfold falseFraction
  simp_rw [← mul_div_assoc, ← sum_div, mul_sum]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro e _
  unfold mass
  conv_rhs => rw [← hl.2, ← sum_sub_distrib]
  exact sum_congr rfl fun h _ => by cases hmatch : matched h e <;> simp [hmatch]

/-- Conditional independence yields the expected false fraction bound for adaptive reports. -/
theorem falseFractionBound {X H E : Type*} [Fintype X] [Fintype H]
    (p : X → ℝ) (latent : H → ℝ) (covered : X → Prop) (reports : X → Finset E)
    (matched : H → E → Bool) (α δ : ℝ)
    (hp : IsMass p) (hl : IsMass latent)
    (ha : 0 ≤ α ∧ α ≤ 1) (_hd : 0 ≤ δ ∧ δ ≤ 1)
    (hCoverage : mass p (fun y => ¬ covered y) ≤ δ)
    (hLower : ∀ y, covered y → ∀ e ∈ reports y,
      1 - α ≤ mass latent (fun h => matched h e = true)) :
    (∑ y, p y * (∑ h, latent h * falseFraction (reports y) matched h)) ≤
      α + (1 - α) * δ := by
  classical
  have conditional (y : X) :
      (∑ h, latent h * falseFraction (reports y) matched h) ≤ if covered y then α else 1 := by
    by_cases yes : covered y
    · rw [ite_eq_left yes, mean_false_fraction latent hl]
      by_cases zero : (reports y).card = 0
      · simpa [zero] using ha.1
      · have card_pos : 0 < ((reports y).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero zero
        apply (div_le_iff₀ card_pos).mpr
        have count : (∑ e ∈ reports y, (1 - mass latent (fun h => matched h e = true))) ≤ ∑ _ ∈ reports y, α :=
          sum_le_sum fun e he => by linarith [hLower y yes e he]
        simpa [nsmul_eq_mul, mul_comm] using count
    · rw [ite_eq_right yes]
      have bound : (∑ h, latent h * falseFraction (reports y) matched h) ≤ ∑ h, latent h := by
        apply sum_le_sum
        intro h _
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (false_fraction_le_one (reports y) matched h) (hl.1 h)
      exact bound.trans_eq hl.2
  have combine : (∑ y, p y * (if covered y then α else 1)) =
      α + (1 - α) * mass p (fun y => ¬ covered y) := by
    unfold mass
    have mean : (∑ y, α * p y) = α := by rw [← mul_sum, hp.2, mul_one]
    conv_rhs => lhs; rw [← mean]
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by by_cases h : covered y <;> simp [h] <;> ring
  have nonneg : 0 ≤ 1 - α := sub_nonneg.mpr ha.2
  calc
    _ ≤ ∑ y, p y * (if covered y then α else 1) :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (conditional y) (hp.1 y)
    _ = _ := combine
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hCoverage nonneg) α

/-- Identical observational laws bound the probability of any nonabstaining decision. -/
theorem abstentionBound {X H : Type*} [Fintype X] (p : X → ℝ)
    (report : X → Option H) (h₀ h₁ : H) (δ : ℝ) (hp : IsMass p) (hne : h₀ ≠ h₁)
    (h0 : mass p (fun y => report y ≠ none ∧ report y ≠ some h₀) ≤ δ)
    (h1 : mass p (fun y => report y ≠ none ∧ report y ≠ some h₁) ≤ δ) :
    1 - 2 * δ ≤ mass p (fun y => report y = none) := by
  classical
  have coverage : 1 ≤ mass p (fun y => report y = none) +
      mass p (fun y => report y ≠ none ∧ report y ≠ some h₀) +
      mass p (fun y => report y ≠ none ∧ report y ≠ some h₁) := by
    unfold mass
    rw [← hp.2, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    cases hy : report y with
    | none => simp [hy]
    | some h =>
      by_cases eq0 : h = h₀ <;> by_cases eq1 : h = h₁
      · exact (hne (eq0.symm.trans eq1)).elim
      · simp [hy,eq0,hne]
      · simp [hy,eq1,Ne.symm hne]
      · simp [hy,eq0,eq1,hp.1 y]
  linarith

end PolytopeCalibration
