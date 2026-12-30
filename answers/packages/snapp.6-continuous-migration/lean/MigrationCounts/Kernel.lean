module

public import MigrationCounts.Counts

@[expose] public noncomputable section

namespace MigrationCounts
open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]
variable {R : Rates D} {n : ℕ} (C : Clock R n)

theorem step_mono (f g : Payoff D) (h : ∀ x, size x ≤ n → f x ≤ g x)
    (x : Counts D) (hx : size x ≤ n) :
    step R C.rate f x ≤ step R C.rate g x := by
  apply div_le_div_of_nonneg_right _ C.positive.le
  apply add_le_add (mul_le_mul_of_nonneg_left (h x hx) (sub_nonneg.mpr (C.cap x hx)))
  apply sum_le_sum
  intro i _
  rcases Nat.eq_zero_or_pos (x i) with hi | hi
  · simp [hi]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · have := size_lose x i hi
    exact mul_le_mul_of_nonneg_left (h _ (by omega)) (release_nn R x i)
  apply sum_le_sum
  intro d _
  exact mul_le_mul_of_nonneg_left (h _ (by rwa [size_move x i d hi])) (R.jump_nn i.1 d)

theorem step_add (R : Rates D) (c : ℝ) (f g : Payoff D) :
    step R c (fun x => f x + g x) = fun x => step R c f x + step R c g x := by
  funext x
  simp only [step, proposals, mul_add, sum_add_distrib, add_div]
  ring

theorem step_mul (R : Rates D) (c a : ℝ) (f : Payoff D) :
    step R c (fun x => a * f x) = fun x => a * step R c f x := by
  funext x
  unfold step proposals
  rw [← mul_div_assoc, mul_add, mul_sum]
  congr 2
  · ring
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm a, mul_add a, mul_sum, mul_left_comm _ a]
  congr 2
  apply sum_congr rfl
  intro d _
  ring

theorem step_mass (R : Rates D) (c : ℝ) (x : Counts D) :
    step R c (fun _ => 1) x = (c - ∑ i, (x i : ℝ) * killed R x i) / c := by
  simp only [step, proposals, intensity, rowRate, mul_one, mul_add, sum_add_distrib]
  ring

theorem step_const (a : ℝ) (ha : 0 ≤ a) (x : Counts D) :
    step R C.rate (fun _ => a) x ≤ a := by
  have he := congrFun (step_mul R C.rate a (fun _ => 1)) x
  simp only [mul_one, step_mass] at he
  rw [he]
  apply mul_le_of_le_one_right ha
  rw [div_le_iff₀ C.positive, one_mul]
  exact sub_le_self _ (sum_nonneg (fun i _ => mul_nonneg (by positivity) (killed_nn R x i)))

theorem step_range (f : Payoff D) (hf : RangeAt n f) :
    RangeAt n (step R C.rate f) := by
  intro x hx
  have h := step_mono C (fun _ => 0) f (fun y hy => (hf y hy).1) x hx
  simp only [step, proposals, mul_zero, sum_const_zero, add_zero, zero_div] at h
  exact ⟨h, (step_mono C f (fun _ => 1) (fun y hy => (hf y hy).2) x hx).trans
    (step_const C 1 zero_le_one x)⟩

theorem step_empty (f : Payoff D) (x : Counts D) (hx : size x = 0) :
    step R C.rate f x = f x := by
  simp [step, intensity, zero_counts x hx, mul_div_cancel_left₀ _ C.positive.ne']

theorem step_dom (f g u : Payoff D) (h : ∀ x, size x ≤ n → |f x - g x| ≤ u x)
    (x : Counts D) (hx : size x ≤ n) :
    |step R C.rate f x - step R C.rate g x| ≤ step R C.rate u x := by
  have h₁ := step_mono C f (fun x => g x + u x)
    (fun y hy => by linarith [(abs_le.mp (h y hy)).2]) x hx
  have h₂ := step_mono C g (fun x => f x + u x)
    (fun y hy => by linarith [(abs_le.mp (h y hy)).1]) x hx
  rw [step_add] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem chain_close (f g : Payoff D) (ε : ℝ) (he : 0 ≤ ε) (h : CloseAt n f g ε) (k : ℕ) :
    CloseAt n (chain R C.rate k f) (chain R C.rate k g) ε := by
  induction k with
  | zero => exact h
  | succ k ih =>
    unfold chain at *
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact fun x hx => (step_dom C _ _ (fun _ => ε) ih x hx).trans (step_const C ε he x)

theorem chain_range (f : Payoff D) (hf : RangeAt n f) (k : ℕ) :
    RangeAt n (chain R C.rate k f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    unfold chain
    rw [Function.iterate_succ_apply']
    exact step_range C _ ih

end MigrationCounts
