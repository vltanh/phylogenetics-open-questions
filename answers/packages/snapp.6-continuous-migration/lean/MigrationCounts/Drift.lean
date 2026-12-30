module

public import MigrationCounts.Kernel
public import MigrationCounts.RootDefs

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {R : Rates D} {n : ℕ} (C : Clock R n)

theorem first_event (R : Rates D) (c : ℝ) (f : Payoff D) (x : Counts D) :
    step R c f x = (c * f x + generator R f x) / c := by
  simp only [step, intensity, generator, rowGenerator, sub_mul, sum_mul, mul_sub,
    sum_sub_distrib, mul_assoc]
  ring

omit [DecidableEq D] in
theorem unit_weights (R : Rates D) (ρ : ℝ) (hr : FloorRate R ρ) :
    Dissipates R (fun _ => 1) ρ := by
  exact ⟨hr.1, fun _ => le_rfl, fun i => by simpa using hr.2 i⟩

omit [DecidableEq D] in
theorem unit_potential (x : Counts D) : potential (fun _ => 1) x = active x := by
  simp [potential, active, size]

omit [DecidableEq D] in
theorem potential_ge {v : D → ℝ} (hv : ∀ d, 1 ≤ v d) (x : Counts D) :
    (size x : ℝ) ≤ potential v x := by
  rw [size, Nat.cast_sum]
  exact sum_le_sum fun i _ => le_mul_of_one_le_right (by positivity) (hv i.1)

theorem potential_gain (v : D → ℝ) (x : Counts D) (i : Tag D) :
    potential v (gain x i) = potential v x + v i.1 := by
  have h : ∀ j, ((gain x i j : ℕ) : ℝ) * v j.1 =
      (x j : ℝ) * v j.1 + if j = i then v j.1 else 0 := by
    intro j
    by_cases he : j = i
    · subst j
      simp [gain, add_mul]
    · simp [gain, he]
  simp [potential, h, sum_add_distrib]

theorem potential_lose (v : D → ℝ) (x : Counts D) (i : Tag D) (hi : 0 < x i) :
    potential v (lose x i) + v i.1 = potential v x := by
  rw [← potential_gain v (lose x i) i]
  congr 1
  funext j
  by_cases h : j = i
  · simp [h, gain, lose, Nat.sub_add_cancel hi]
  · simp [gain, lose, h]

theorem drift_row (R : Rates D) (v : D → ℝ) (ρ : ℝ) (h : Dissipates R v ρ)
    (x : Counts D) (i : Tag D) (hi : 0 < x i) :
    rowGenerator R x i (potential v) ≤ -ρ * v i.1 := by
  have hv : 0 ≤ v i.1 := zero_le_one.trans (h.2.1 i.1)
  have hdrop := potential_lose v x i hi
  have hrem : 0 ≤ potential v (lose x i) :=
    (Nat.cast_nonneg _).trans (potential_ge h.2.1 _)
  have hmove : ∀ d, potential v (move x i d) =
      potential v x - (v i.1 - v d) := by
    intro d
    rw [move, potential_gain]
    dsimp
    linarith
  have hr : R.reset i ≤ release R x i := by
    have := R.coal_nn i.1
    exact le_add_of_nonneg_right (by positivity)
  have hk : R.reset (other i) ≤ killed R x i := by
    have := R.coal_nn i.1
    exact le_add_of_nonneg_right (by positivity)
  have h₁ := mul_le_mul_of_nonneg_right hr hv
  have h₂ := mul_le_mul_of_nonneg_right hk hv
  have h₃ := mul_le_mul_of_nonneg_left (show v i.1 ≤ potential v x by linarith)
    (killed_nn R x i)
  unfold rowGenerator proposals rowRate
  simp only [hmove, mul_sub, sum_sub_distrib, ← sum_mul]
  have hh := h.2.2 i
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hh
  linarith [congrArg (fun a => release R x i * a) hdrop]

theorem drift (v : D → ℝ) (ρ : ℝ) (h : Dissipates R v ρ) (x : Counts D) :
    step R C.rate (potential v) x ≤ (1 - ρ / C.rate) * potential v x := by
  have hg : generator R (potential v) x ≤ -ρ * potential v x := by
    rw [potential, mul_sum]
    apply sum_le_sum
    intro i _
    rcases Nat.eq_zero_or_pos (x i) with hi | hi
    · simp [hi]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (drift_row R v ρ h x i hi) (by positivity)
  rw [first_event, div_le_iff₀ C.positive]
  have hc := C.positive.ne'
  have he : (1 - ρ / C.rate) * potential v x * C.rate =
      C.rate * potential v x + -ρ * potential v x := by field_simp; ring
  rw [he]
  exact add_le_add_right hg _

end MigrationCounts
