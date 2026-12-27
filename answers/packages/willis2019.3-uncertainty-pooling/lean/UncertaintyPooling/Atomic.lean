import UncertaintyPooling.Scores

namespace UncertaintyPooling

noncomputable section

theorem atomic_total {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (p : AtomicLaw A R) : total (atomicFirst p) = ∑ a, p.weight a * p.radius a := by
  unfold total atomicFirst
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp [mul_ite, eq_comm]

theorem atomic_first_nonneg {A R : Type*} [Fintype A] [DecidableEq R]
    (p : AtomicLaw A R) (j : R) : 0 ≤ atomicFirst p j := by
  apply Finset.sum_nonneg
  intro a ha
  apply mul_nonneg (p.weight_nonneg a)
  split_ifs
  · exact p.radius_nonneg a
  · exact le_refl 0

theorem atomic_variance_identity {A R : Type*} [Fintype A]
    (p : AtomicLaw A R) :
    (∑ a, p.weight a * (p.radius a - ∑ b, p.weight b * p.radius b) ^ 2) =
      atomicSecond p - (∑ b, p.weight b * p.radius b) ^ 2 := by
  let M := ∑ b, p.weight b * p.radius b
  change (∑ a, p.weight a * (p.radius a - M) ^ 2) = atomicSecond p - M ^ 2
  calc
    _ = ∑ a, (p.weight a * (p.radius a) ^ 2 -
        2 * M * (p.weight a * p.radius a) + p.weight a * M ^ 2) := by
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = atomicSecond p - 2 * M * M + (∑ a, p.weight a) * M ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul]
      rfl
    _ = _ := by rw [p.weight_sum]; ring

theorem atomic_moment_feasible {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (p : AtomicLaw A R) :
    (total (atomicFirst p)) ^ 2 ≤ atomicSecond p ∧
      (total (atomicFirst p) = 0 → atomicSecond p = 0) := by
  rw [atomic_total]
  constructor
  · have hn : 0 ≤ ∑ a, p.weight a * (p.radius a - ∑ b, p.weight b * p.radius b) ^ 2 :=
      Finset.sum_nonneg (fun a _ => mul_nonneg (p.weight_nonneg a) (sq_nonneg _))
    rw [atomic_variance_identity] at hn
    linarith
  · intro hz
    have hterm : ∀ a, p.weight a * p.radius a = 0 := by
      intro a
      have hle := Finset.single_le_sum
        (fun b _ => mul_nonneg (p.weight_nonneg b) (p.radius_nonneg b))
        (Finset.mem_univ a)
      have hnon := mul_nonneg (p.weight_nonneg a) (p.radius_nonneg a)
      linarith
    unfold atomicSecond
    apply Finset.sum_eq_zero
    intro a ha
    calc
      p.weight a * (p.radius a) ^ 2 = (p.weight a * p.radius a) * p.radius a := by ring
      _ = 0 := by rw [hterm]; ring

theorem atomic_risk_formula {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R]
    (p : AtomicLaw A R) (j : R) (r : ℝ) :
    atomicRisk p j r = atomicSecond p + r ^ 2 - 2 * r * folded (atomicFirst p) j := by
  have each : ∀ a, p.weight a * squaredDistance j r (p.ray a) (p.radius a) =
      p.weight a * (p.radius a) ^ 2 + p.weight a * r ^ 2 -
        2 * r * (2 * (p.weight a * if p.ray a = j then p.radius a else 0) -
          p.weight a * p.radius a) := by
    intro a
    by_cases heq : p.ray a = j
    · subst j
      simp only [squaredDistance, ite_true]
      ring
    · have hne : j ≠ p.ray a := Ne.symm heq
      simp only [squaredDistance, ite_eq_right hne, ite_eq_right heq]
      ring
  unfold atomicRisk
  simp_rw [each]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, p.weight_sum]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← atomic_total p]
  simp only [one_mul, folded, atomicFirst, atomicSecond]

/-- Every feasible moment record has an actual finite probability law using
at most one atom per ray plus the origin. -/
theorem realize_moments_with_support {R : Type*} [Fintype R] [DecidableEq R]
    (anchor : R) (m : Moments R) :
    ∃ p : AtomicLaw (Option R) R,
      atomicFirst p = m.first ∧ atomicSecond p = m.second ∧
      ∀ j, m.first j = 0 → p.weight (some j) = 0 := by
  let M := total m.first
  by_cases hzero : M = 0
  · have hm : ∀ j, m.first j = 0 := by
      intro j
      have h1 := first_le_total m j
      have h2 := m.nonneg j
      change M = 0 at hzero
      change m.first j ≤ M at h1
      linarith
    have hq : m.second = 0 := m.zero_second hzero
    let p : AtomicLaw (Option R) R := {
      weight := fun o => match o with | none => 1 | some _ => 0
      ray := fun o => o.getD anchor
      radius := fun _ => 0
      weight_nonneg := by intro o; cases o <;> norm_num
      radius_nonneg := by intro o; exact le_refl 0
      weight_sum := by simp [Fintype.sum_option] }
    refine ⟨p, ?_, ?_, ?_⟩
    · funext j
      simp [p, atomicFirst, hm]
    · simp [p, atomicSecond, hq]
    · intro j hj
      rfl
  · have hM : 0 < M := lt_of_le_of_ne (total_nonneg m.nonneg) (Ne.symm hzero)
    have hQ : 0 < m.second := by
      have hs := m.sq_le
      change M ^ 2 ≤ m.second at hs
      nlinarith [sq_pos_of_pos hM]
    have fraction : M ^ 2 / m.second ≤ 1 := by
      apply (div_le_iff₀ hQ).mpr
      simpa [M] using m.sq_le
    let p : AtomicLaw (Option R) R := {
      weight := fun o => match o with
        | none => 1 - M ^ 2 / m.second
        | some j => m.first j * M / m.second
      ray := fun o => o.getD anchor
      radius := fun o => match o with | none => 0 | some _ => m.second / M
      weight_nonneg := by
        intro o
        cases o with
        | none => linarith
        | some j => exact div_nonneg (mul_nonneg (m.nonneg j) (le_of_lt hM)) (le_of_lt hQ)
      radius_nonneg := by
        intro o
        cases o with
        | none => exact le_refl 0
        | some j => exact div_nonneg (le_of_lt hQ) (le_of_lt hM)
      weight_sum := by
        rw [Fintype.sum_option, ← Finset.sum_div, ← Finset.sum_mul]
        change 1 - M ^ 2 / m.second + M * M / m.second = 1
        ring }
    have product : ∀ j, (m.first j * M / m.second) * (m.second / M) = m.first j := by
      intro j
      field_simp [ne_of_gt hM, ne_of_gt hQ]
      <;> ring
    refine ⟨p, ?_, ?_, ?_⟩
    · funext j
      simp [p, atomicFirst, Fintype.sum_option, mul_ite, product]
    · simp only [p, atomicSecond, Fintype.sum_option, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_add]
      calc
        (∑ j, (m.first j * M / m.second) * (m.second / M) ^ 2) =
            ∑ j, m.first j * (m.second / M) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [pow_two, ← mul_assoc, product]
        _ = M * (m.second / M) := by rw [← Finset.sum_mul]; rfl
        _ = m.second := by field_simp [ne_of_gt hM]
    · intro j hj
      simp [p, hj]

theorem realize_moments {R : Type*} [Fintype R] [DecidableEq R]
    (anchor : R) (m : Moments R) :
    ∃ p : AtomicLaw (Option R) R,
      atomicFirst p = m.first ∧ atomicSecond p = m.second := by
  rcases realize_moments_with_support anchor m with ⟨p, hp, hq, _⟩
  exact ⟨p, hp, hq⟩

end

end UncertaintyPooling
