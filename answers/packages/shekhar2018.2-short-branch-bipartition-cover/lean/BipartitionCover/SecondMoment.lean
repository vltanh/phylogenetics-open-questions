module
public import BipartitionCover.FiniteLaw
@[expose] public section
namespace BipartitionCover
open scoped BigOperators

/-- Cauchy--Schwarz for the exact nonzero-event indicator, by a nonnegative square. -/
theorem positive_functional_second_moment {X : Type*} (F : PositiveFunctional X)
    (Y : X → ℝ) (hY : ∀ x, 0 ≤ Y x)
    (hsecond : 0 < F.apply (fun x => Y x ^ 2)) :
    (F.apply Y)^2 ≤
      F.apply (fun x => if Y x = 0 then 0 else 1) * F.apply (fun x => Y x ^ 2) := by
  classical
  let m₁ := F.apply Y
  let m₂ := F.apply (fun x => Y x^2)
  let p := F.apply (fun x => if Y x = 0 then 0 else 1)
  let c := m₁ / m₂
  have hsq := F.nonneg
    (fun x => (c * Y x - (if Y x = 0 then 0 else 1))^2)
    (fun x => sq_nonneg _)
  have heq : (fun x => (c * Y x - (if Y x = 0 then 0 else 1))^2) =
      (fun x => c^2 * (Y x)^2 + (-2*c) * Y x +
        (if Y x = 0 then 0 else 1)) := by
    funext x
    by_cases hx : Y x = 0 <;> simp [hx] <;> ring
  rw [heq, F.add, F.add, F.smul, F.smul] at hsq
  change 0 ≤ c^2*m₂ + (-2*c)*m₁+p at hsq
  have hz : m₂ ≠ 0 := ne_of_gt hsecond
  have hid : m₂ * (c^2*m₂ + (-2*c)*m₁+p) = m₂*p-m₁^2 := by
    dsimp [c]
    field_simp [hz]
    <;> ring
  have hm := mul_nonneg hsecond.le hsq
  rw [hid] at hm
  change m₁^2 ≤ p*m₂
  nlinarith

variable {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]

/-- Cauchy--Schwarz for the actual iid missing-target experiment. -/
theorem iid_second_moment_bound (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ)
    (hsecond : 0 < secondMoment μ hits k) :
    (firstMoment μ hits k)^2 ≤ failure μ hits k * secondMoment μ hits k := by
  have h := positive_functional_second_moment (runFunctional μ hits k)
    (fun S : Finset I => (S.card:ℝ)) (fun S => by positivity) hsecond
  have heq : (fun S : Finset I => if (S.card:ℝ) = 0 then (0:ℝ) else 1) =
      failurePayoff := by
    funext S
    simp [failurePayoff, Nat.cast_eq_zero, Finset.card_eq_zero]
  simpa only [heq, runFunctional, firstMoment, secondMoment, failure] using h

/-- The diagonal and off-diagonal missing-event probabilities yield the second moment. -/
theorem relative_second_moment (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ)
    (B : ℝ) (hB : 0 ≤ B)
    (hpairs : ∀ i j, i ≠ j → (jointMissingMass μ hits i j)^k ≤
      B * (missingMass μ hits i)^k * (missingMass μ hits j)^k) :
    secondMoment μ hits k ≤ firstMoment μ hits k + B*(firstMoment μ hits k)^2 := by
  classical
  rw [second_moment_formula, first_moment_formula]
  calc
    (∑ i, ∑ j, jointMissingMass μ hits i j ^ k) ≤
        ∑ i, ∑ j, ((if i = j then missingMass μ hits i ^ k else 0) +
          B * missingMass μ hits i ^ k * missingMass μ hits j ^ k) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      by_cases hij : i = j
      · subst j
        simp only [ite_true, joint_missing_diag]
        have hq : 0 ≤ missingMass μ hits i ^ k := pow_nonneg (missing_nonneg μ hits i) k
        exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hB hq) hq)
      · simpa [hij] using hpairs i j hij
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      congr 1
      let Q (i : I) := missingMass μ hits i ^ k
      change (∑ i, ∑ j, B * Q i * Q j) = B * (∑ i, Q i)^2
      calc
        (∑ i, ∑ j, B * Q i * Q j) = ∑ i, (B * Q i) * (∑ j, Q j) := by
          simp only [Finset.mul_sum]
        _ = (∑ i, B * Q i) * (∑ j, Q j) := by rw [Finset.sum_mul]
        _ = B * (∑ i, Q i)^2 := by rw [← Finset.mul_sum]; ring

/-- Algebraic conversion of a small joint hit probability to multiplicative absence control. -/
theorem absence_pair_factor {q r z u m : ℝ}
    (hu0 : 0 ≤ u) (hu : u ≤ 1/2) (hm : 0 < m)
    (hq : 1-u ≤ q) (hr : 1-u ≤ r) (hq1 : q ≤ 1) (hr1 : r ≤ 1)
    (hjoint : 1-q-r+z ≤ 2*u/m) :
    z ≤ q*r*(1+8*u/m) := by
  have hq0 : 0 ≤ q := by linarith
  have hr0 : 0 ≤ r := by linarith
  have hp : (1/4:ℝ) ≤ q*r := by
    have h := mul_le_mul (show (1/2:ℝ) ≤ q by linarith)
      (show (1/2:ℝ) ≤ r by linarith) (by norm_num : (0:ℝ) ≤ 1/2) hq0
    norm_num at h
    exact h
  have hnon := mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hr1)
  have hscale := mul_le_mul_of_nonneg_left hp (show 0 ≤ 8*u/m by positivity)
  have hratio : 2*u/m ≤ (8*u/m)*(q*r) := by
    calc
      2*u/m = (8*u/m)*(1/4) := by ring
      _ ≤ _ := hscale
  calc
    z ≤ q*r + 2*u/m := by nlinarith [hjoint, hnon]
    _ ≤ q*r + (8*u/m)*(q*r) := by gcongr
    _ = _ := by ring

/-- Exact finite obstruction. Its hypotheses are checked with rational arithmetic in examples. -/
theorem finite_cover_obstruction (μ : FiniteLaw Ω) (hits : Ω → Finset I) (k : ℕ)
    (u m : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 1/2) (hm : 0 < m)
    (hmarg : ∀ i, 1-u ≤ missingMass μ hits i ∧ missingMass μ hits i ≤ 1)
    (hjoint : ∀ i j, i ≠ j →
      1-missingMass μ hits i-missingMass μ hits j+jointMissingMass μ hits i j ≤ 2*u/m)
    (hfirst : 4 ≤ (Fintype.card I:ℝ)*(1-u)^k)
    (hfactor : (1+8*u/m)^k ≤ 5/4) :
    2/3 ≤ failure μ hits k := by
  classical
  let B := (1+8*u/m)^k
  have hB : 0 ≤ B := pow_nonneg (by positivity) k
  have hq : ∀ i, 0 ≤ missingMass μ hits i := missing_nonneg μ hits
  have hpairs : ∀ i j, i ≠ j → jointMissingMass μ hits i j ^ k ≤
      B * missingMass μ hits i ^ k * missingMass μ hits j ^ k := by
    intro i j hij
    have h := absence_pair_factor hu0 hu hm (hmarg i).1 (hmarg j).1
      (hmarg i).2 (hmarg j).2 (hjoint i j hij)
    have hp := pow_le_pow_left₀ (joint_missing_nonneg μ hits i j) h k
    simpa [B, mul_pow, mul_assoc, mul_comm, mul_left_comm] using hp
  have hrel := relative_second_moment μ hits k B hB hpairs
  have hM : 4 ≤ firstMoment μ hits k := by
    rw [first_moment_formula]
    apply le_trans hfirst
    calc
      (Fintype.card I:ℝ)*(1-u)^k = ∑ _i : I, (1-u)^k := by simp
      _ ≤ ∑ i, (missingMass μ hits i)^k :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by linarith) (hmarg i).1 k
  have hsecond_ge : firstMoment μ hits k ≤ secondMoment μ hits k := by
    unfold firstMoment secondMoment
    apply run_mono
    intro S
    have hn : S.card ≤ S.card*S.card := Nat.le_mul_self S.card
    have hcast : (S.card:ℝ) ≤ (S.card:ℝ)*(S.card:ℝ) := by exact_mod_cast hn
    simpa [pow_two] using hcast
  have hspos : 0 < secondMoment μ hits k := by linarith
  have hcs := iid_second_moment_bound μ hits k hspos
  have hf0 : 0 ≤ failure μ hits k := by
    unfold failure
    apply run_nonneg
    intro S
    simp only [failurePayoff]
    split <;> norm_num
  have hrel' : secondMoment μ hits k ≤
      firstMoment μ hits k + (5/4)*(firstMoment μ hits k)^2 := by
    apply le_trans hrel
    exact add_le_add_right (mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)) _
  by_contra hfail
  have hlt : failure μ hits k < 2/3 := lt_of_not_ge hfail
  have hpositive : 0 < firstMoment μ hits k + (5/4)*(firstMoment μ hits k)^2 := by
    nlinarith [sq_nonneg (firstMoment μ hits k)]
  have hmul := mul_le_mul_of_nonneg_left hrel' hf0
  have hstrict := mul_lt_mul_of_pos_right hlt hpositive
  have hpoly := mul_nonneg (show 0 ≤ firstMoment μ hits k by linarith)
    (show 0 ≤ firstMoment μ hits k-4 by linarith)
  nlinarith

end BipartitionCover
