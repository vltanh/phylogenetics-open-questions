module

public import LocusQuartets.KingmanBoundedHistory

set_option autoImplicit false

@[expose] public noncomputable section

namespace LocusQuartets.Kingman.Bounded

open scoped NNReal
open Root (Split)

variable {m : ℕ} {u : Split} (f : ℝ → ℝ)

/-- Apply a test to the contrast when the first marked pair forms. -/
def payoff (u : Split) (p : Pair m) := f (reward u p)

theorem early_payoff (hu : u ≠ .xy) : pairMean (payoff (m := 2) f u) = f 1 := by
  have h : ∀ p ∈ pairs 2, resolves p = .xy := by decide
  have he (p : Pair 2) (hp : p ∈ pairs 2) : payoff f u p = f 1 := by
    simp [payoff,reward,h p hp,hu.symm]
  rw [pairMean,Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul,mul_comm,
    mul_div_cancel_right₀ _ (pairs_pos (by decide : 2 ≤ 2)).ne']

theorem late_payoff (hu : u ≠ .xy) (hm : m = 3 ∨ m = 4) :
    pairMean (payoff (m := m) f u) = fair f := by
  have he (p : Pair m) :
      payoff f u p = (if resolves p = .xy then f 1 - f 0 else 0) +
        (if resolves p = u then f (-1) - f 0 else 0) + f 0 := by
    by_cases h : resolves p = .xy
    · simp [payoff,reward,h,hu.symm]
    · by_cases h' : resolves p = u <;> simp [payoff,reward,h,h',hu]
  have hc (a : Split) :
      ((pairs m).filter (fun p => resolves p = a)).card = if m = 3 then 2 else 4 := by
    rcases hm with rfl|rfl <;> cases a <;> decide
  simp only [pairMean,fair,he,Finset.sum_add_distrib,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,hc,pairs_card]
  rcases hm with rfl|rfl <;> norm_num <;> ring

/-- The event mass dominates the expected contrast in every count state. -/
structure Valid (V : Value) : Prop where
  full : Probability V.full
  nonneg : 0 ≤ V.score
  le : V.score ≤ V.full

theorem Symmetric.valid {V : Value} (h : Symmetric V) : Valid V := by
  exact ⟨h.prob, h.fair.ge, by rw [h.fair]; exact fun n => (h.prob n).1⟩

variable {V : Value} {y z : Pair m → ℝ} (N : Capacity)

theorem Valid.score (h : Valid V) : Probability V.score :=
  fun n => ⟨h.nonneg n,(h.le n).trans (h.full _).2⟩

theorem Valid.addLineages (h : Valid V) (r : ℕ) : Valid (Bounded.addLineages r V) :=
  ⟨fun n => h.full (n+r),fun n => h.nonneg (n+r),fun n => h.le (n+r)⟩

private theorem avoid_le_tick (h : Valid V) (m n : ℕ) :
    avoid N m V.full n ≤ tick N V.full n := by
  have h₁ : hidden N m n ≤ active N n :=
    max_le (active_unit N n).1 (sub_le_self _ (active_unit N m).1)
  have h₂ : 1-active N m-hidden N m n ≤ 1-active N n := by
    linarith [show active N n - active N m ≤ hidden N m n from le_max_right _ _]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (h.full _).1)
    (mul_le_mul_of_nonneg_right h₂ (h.full _).1)

theorem Valid.pairTick (h : Valid V) (hy : 0 ≤ pairMean y ∧ pairMean y ≤ 1) :
    Valid (Bounded.pairTick N y V) := by
  refine ⟨tick_bounds N h.full,fun n => ?_,fun n => ?_⟩
  · exact add_nonneg (mul_nonneg hy.1 (sub_nonneg.mpr (avoid_le_tick N h m n)))
      (avoid_bounds N _ h.score _).1
  · exact le_trans (add_le_add (mul_le_of_le_one_left (sub_nonneg.mpr (avoid_le_tick N h m n)) hy.2)
      (avoid_mono N m h.le n)) (le_of_eq (sub_add_cancel _ _))

theorem Valid.iterate (h : Valid V) (hy : 0 ≤ pairMean y ∧ pairMean y ≤ 1) (k : ℕ) :
    Valid ((Bounded.pairTick N y)^[k] V) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.pairTick N hy

theorem Valid.interval (h : Valid V) (hy : 0 ≤ pairMean y ∧ pairMean y ≤ 1) (t : ℝ≥0) :
    Valid (Bounded.interval N y t V) := by
  refine ⟨evolve_prob N t h.full,fun n => ?_,fun n => ?_⟩
  · exact (average_unit N t (fun k => (h.iterate N hy k).score n)).1
  · exact average_le N t (fun k => (h.iterate N hy k).score n)
      (fun k => ticks_bounds N k h.full n)
      (fun k => by rw [← pairTick_full N y V]; exact (h.iterate N hy k).le n)

theorem Valid.trace (h : Valid V) (hy : 0 ≤ pairMean y ∧ pairMean y ≤ 1) (s : Path) :
    Valid (Bounded.trace N y s V) := by
  induction s with
  | nil => exact h
  | cons x s ih => exact (ih.interval N hy x.duration).addLineages x.arrivals

/-- Replace the fair component by its test average and a forced true
split by the value of the test at one. -/
def transform (V : Value) : Value where
  full := V.full
  score n := fair f * V.full n + (f 1 - fair f)*V.score n

def Transforms (y z : Pair m → ℝ) : Prop :=
  pairMean z = fair f + (f 1 - fair f)*pairMean y

theorem transforms_early (hu : u ≠ .xy) :
    Transforms f (reward (m := 2) u) (payoff f u) := by
  rw [Transforms,early_mean hu,early_payoff f hu]
  ring

theorem transforms_late (hu : u ≠ .xy) (hm : m = 3 ∨ m = 4) :
    Transforms f (reward (m := m) u) (payoff f u) := by
  rw [Transforms,late_mean u hm,late_payoff f hu hm]
  ring

theorem transform_tick (hz : Transforms f y z) (V : Value) :
    pairTick N z (transform f V) = transform f (pairTick N y V) := by
  unfold Transforms at hz
  simp only [pairTick,transform,hz,avoid]
  congr 1
  funext n
  ring

theorem transform_interval (hy : 0 ≤ pairMean y ∧ pairMean y ≤ 1) (hz : Transforms f y z)
    (h : Valid V) (t : ℝ≥0) : interval N z t (transform f V) = transform f (interval N y t V) := by
  have he (k : ℕ) : (pairTick N z)^[k] (transform f V) = transform f ((pairTick N y)^[k] V) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,transform_tick f N hz]
  simp only [interval,transform,evolve]
  congr 1
  funext n
  have h₁ := average_sum N t (fun k => ticks_bounds N k h.full n)
  have h₂ := average_sum N t (fun k => (h.iterate N hy k).score n)
  apply HasSum.tsum_eq
  refine ((h₁.mul_left (fair f)).add (h₂.mul_left (f 1 - fair f))).congr_fun fun k => ?_
  change weight N t k * ((pairTick N z)^[k] (transform f V)).score n = _
  rw [he]
  simp only [transform,pairTick_full]
  ring

theorem transform_trace (hy : 0 ≤ pairMean y ∧ pairMean y ≤ 1) (hz : Transforms f y z)
    (h : Valid V) (s : Path) : trace N z s (transform f V) = transform f (trace N y s V) := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    rw [trace,trace,ih,transform_interval f N hy hz (h.trace N hy s) x.duration]
    rfl

end LocusQuartets.Kingman.Bounded
