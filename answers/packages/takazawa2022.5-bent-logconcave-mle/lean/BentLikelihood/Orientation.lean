import BentLikelihood.Defs

noncomputable section
open Set
namespace BentLikelihood

theorem secant_bound_iff {κ c x y s t : ℝ} (hκ : 0 < κ)
    (hs : 0 < s) (ht : 0 < t) :
    SecantBound κ c x y s t ↔
      BendPair κ ((x - c) / s) ((y - c) / t) := by
  have h₁ : 0 < κ * t + s := by positivity
  have h₂ : 0 < t + κ * s := by positivity
  have e₁ : (κ * ((x - c) / s) + (y - c) / t) * (s * t) =
      κ * t * x + s * y - c * (κ * t + s) := by
    field_simp [ne_of_gt hs, ne_of_gt ht]
    ring
  have e₂ : (((x - c) / s) + κ * ((y - c) / t)) * (s * t) =
      t * x + κ * s * y - c * (t + κ * s) := by
    field_simp [ne_of_gt hs, ne_of_gt ht]
    ring
  simp only [SecantBound, ge_iff_le, min_le_iff, div_le_iff₀ h₁, div_le_iff₀ h₂,
    BendPair]
  constructor
  · rintro (h | h)
    · left
      apply (mul_le_mul_iff_left₀ (mul_pos hs ht)).mp
      rw [e₁]
      nlinarith
    · right
      apply (mul_le_mul_iff_left₀ (mul_pos hs ht)).mp
      rw [e₂]
      nlinarith
  · rintro (h | h)
    · left
      have := (mul_le_mul_iff_left₀ (mul_pos hs ht)).mpr h
      rw [e₁] at this
      nlinarith
    · right
      have := (mul_le_mul_iff_left₀ (mul_pos hs ht)).mpr h
      rw [e₂] at this
      nlinarith

theorem bend_pair_symm {κ a b : ℝ} (h : BendPair κ a b) : BendPair κ b a := by
  rcases h with h | h
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

theorem no_two_positive {κ a b : ℝ} (hκ : 0 < κ)
    (h : BendPair κ a b) (ha : 0 < a) : b < 0 := by
  by_contra hb
  have hb' : 0 ≤ b := le_of_not_gt hb
  have hκa : 0 < κ * a := mul_pos hκ ha
  have hκb : 0 ≤ κ * b := mul_nonneg hκ.le hb'
  rcases h with h | h <;> linarith

theorem oriented_pair {κ a b : ℝ} (hκ : 1 ≤ κ) (hb : b ≤ 0)
    (h : BendPair κ a b) : a + κ * b ≤ 0 := by
  rcases h with h | h
  · by_cases ha : a ≤ 0
    · have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ κ) hb
      linarith
    · have h₁ := mul_nonneg (by linarith : 0 ≤ κ - 1) (le_of_not_ge ha)
      have h₂ := mul_nonneg (by linarith : 0 ≤ κ - 1) (neg_nonneg.mpr hb)
      nlinarith
  · exact h

theorem bend_pair_of_sum_nonpos {κ a b : ℝ} (hκ : 1 ≤ κ)
    (h : a + b ≤ 0) : BendPair κ a b := by
  by_cases ha : a ≤ 0
  · left
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ κ - 1) ha
    nlinarith
  · right
    have hb : b ≤ 0 := by linarith
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ κ - 1) hb
    nlinarith

theorem scaled_implies_bent {ι : Type*} [DecidableEq ι]
    {κ : ℝ} {r : ι} {S : ι → Set ℝ} (hκ : 1 ≤ κ)
    (h : ScaledFamily κ r S) : BentFamily κ S := by
  intro i j hij a ha b hb
  have h' := h i j hij a ha b hb
  by_cases hir : i = r
  · have hjr : j ≠ r := by intro h; exact hij (hir.trans h.symm)
    right
    simpa [hir, hjr] using h'
  · by_cases hjr : j = r
    · left
      simpa [hir, hjr] using h'
    · have hsum : a + b ≤ 0 := by
        have hp : 0 < κ := by linarith
        have hh : κ * (a + b) ≤ 0 := by simpa [hir, hjr, mul_add] using h'
        exact (mul_le_mul_iff_right₀ hp).mp (by simpa using hh)
      exact bend_pair_of_sum_nonpos hκ hsum

theorem bent_implies_scaled {ι : Type*} [Nonempty ι] [DecidableEq ι]
    {κ : ℝ} {S : ι → Set ℝ} (hκ : 1 ≤ κ) (h : BentFamily κ S) :
    ∃ r, ScaledFamily κ r S := by
  classical
  have hκp : 0 < κ := by linarith
  by_cases hp : ∃ r a, a ∈ S r ∧ 0 < a
  · obtain ⟨r, a₀, ha₀, ha₀p⟩ := hp
    have hothers : ∀ j, j ≠ r → ∀ b ∈ S j, b ≤ 0 := by
      intro j hj b hb
      exact (no_two_positive hκp (h r j (Ne.symm hj) a₀ ha₀ b hb) ha₀p).le
    refine ⟨r, ?_⟩
    intro i j hij a ha b hb
    by_cases hir : i = r
    · have hjr : j ≠ r := by intro hjr; exact hij (hir.trans hjr.symm)
      simpa [hir, hjr] using oriented_pair hκ (hothers j hjr b hb) (h i j hij a ha b hb)
    · by_cases hjr : j = r
      · have hpair := oriented_pair hκ (hothers i hir a ha)
          (bend_pair_symm (h i j hij a ha b hb))
        simpa [hir, hjr, add_comm] using hpair
      · have hai := hothers i hir a ha
        have hbj := hothers j hjr b hb
        have h₁ := mul_nonpos_of_nonneg_of_nonpos hκp.le hai
        have h₂ := mul_nonpos_of_nonneg_of_nonpos hκp.le hbj
        simpa [hir, hjr] using add_nonpos h₁ h₂
  · have hall : ∀ i a, a ∈ S i → a ≤ 0 := by
      intro i a ha
      by_contra hpos
      exact hp ⟨i, a, ha, lt_of_not_ge hpos⟩
    let r : ι := Classical.choice inferInstance
    refine ⟨r, ?_⟩
    intro i j hij a ha b hb
    have hai := hall i a ha
    have hbj := hall j b hb
    have h₁ : (if i = r then a else κ * a) ≤ 0 := by
      split_ifs <;> first | exact hai | exact mul_nonpos_of_nonneg_of_nonpos hκp.le hai
    have h₂ : (if j = r then b else κ * b) ≤ 0 := by
      split_ifs <;> first | exact hbj | exact mul_nonpos_of_nonneg_of_nonpos hκp.le hbj
    exact add_nonpos h₁ h₂

theorem bent_iff_union_scaled {ι : Type*} [Nonempty ι] [DecidableEq ι]
    {κ : ℝ} {S : ι → Set ℝ} (hκ : 1 ≤ κ) :
    BentFamily κ S ↔ ∃ r, ScaledFamily κ r S :=
  ⟨bent_implies_scaled hκ, fun ⟨_, h⟩ => scaled_implies_bent hκ h⟩

theorem pair_midpoint_counterexample {κ : ℝ} (hκ : 1 < κ) :
    BendPair κ κ (-1) ∧ BendPair κ (-1) κ ∧
      ¬ BendPair κ ((κ - 1) / 2) ((κ - 1) / 2) := by
  refine ⟨Or.inr (by simp), Or.inl (by simp), ?_⟩
  have hpos : 0 < (κ - 1) / 2 := by linarith
  have hmul : 0 < κ * ((κ - 1) / 2) := mul_pos (by linarith) hpos
  rintro (h | h) <;> linarith

end BentLikelihood
