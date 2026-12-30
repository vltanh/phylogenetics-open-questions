module

public import WeightedSoftwired.Cover

@[expose] public section

namespace WeightedSoftwired

variable {A E : Type*} [Fintype A]

theorem branch_functional (z : ℝ) (w f : A → ℝ) :
    (∑ s, w s * branch z f s) =
    ∑ s, (z * w s + (1-z) * (∑ t, w t) * unitMass A) * f s := by
  have left : (∑ s, w s * branch z f s) =
      z * (∑ s, w s * f s) + (∑ s, w s) * ((1-z) * average f) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold branch
    ring
  rw [left]
  conv_rhs =>
    enter [2,s]
    rw [add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold average
  ring

theorem endpoint_choice (z : ℝ) (h : 0 ≤ z ∧ z ≤ 1) (w f : A → ℝ) :
    (∑ s, w s * branch z f s) ≤ (∑ s, w s * f s) ∨
    (∑ s, w s * branch z f s) ≤ (∑ s, w s * average f) := by
  have hlin : (∑ s, w s * branch z f s) =
      z * (∑ s, w s * f s) + (1-z) * (∑ s, w s * average f) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold branch
    ring
  rw [hlin]
  rcases le_total (∑ s, w s * f s) (∑ s, w s * average f) with hle | hle
  · right
    nlinarith [mul_le_mul_of_nonneg_left hle h.1]
  · left
    nlinarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr h.2)]

variable [DecidableEq A] [Nontrivial A]

/-- Endpoint elimination for any linear functional on the conditional vector. -/
theorem endpoint_cover (T : Display A E) (θ : E → ℝ) (hθ : validRates θ)
    (w : A → ℝ) :
    ∃ g, Cover T g ∧ (∑ s, w s * conditional θ T s) ≤ ∑ s, w s * g s := by
  induction T generalizing w with
  | blank =>
    refine ⟨_, Cover.free 0 (fun _ => trivial) (fun h => False.elim h), ?_⟩
    simp [conditional]
  | tip a =>
    refine ⟨_, Cover.fixed a 0 rfl, ?_⟩
    simp [conditional, spike]
  | attach T P U it iu =>
    let z := ∏ e ∈ P, θ e
    let v := branch z (conditional θ U)
    obtain ⟨f, hf, h₁⟩ := it (fun s => w s * v s)
    let b := fun s => w s * f s
    have hparent : (∑ s, w s * conditional θ (.attach T P U) s) ≤
        ∑ s, b s * branch z (conditional θ U) s := by
      simpa only [conditional, b, v, z, mul_assoc, mul_comm, mul_left_comm] using h₁
    obtain ⟨g,hg,h₂⟩ := iu (fun s => z * b s + (1-z) * (∑ t, b t) * unitMass A)
    rw [← branch_functional, ← branch_functional] at h₂
    have hab := hparent.trans h₂
    rcases endpoint_choice z (path_rate hθ P) b g with hc | hc
    · refine ⟨_, cover_copy P hf hg, ?_⟩
      simpa only [b, mul_assoc] using hab.trans hc
    · refine ⟨_, cover_reset P hf hg, ?_⟩
      simpa only [b, mul_assoc] using hab.trans hc

theorem profile_upper (T : Display A E) (hobs : observed T) (p : ℕ) (hp : pars T p)
    (θ : E → ℝ) (hθ : validRates θ) :
    probability T θ ≤ 1 / alphabet A ^ (p+1) := by
  obtain ⟨g,hg,h⟩ := endpoint_cover T θ hθ (fun _ => 1)
  simp only [one_mul] at h
  have hl := cover_limit hobs p hp hg
  have he : unitMass A ^ (p+1) = 1 / alphabet A ^ (p+1) := by
    simp [unitMass]
  exact (mul_le_mul_of_nonneg_right h (unit_nonneg A)).trans (hl.trans_eq he)

end WeightedSoftwired
