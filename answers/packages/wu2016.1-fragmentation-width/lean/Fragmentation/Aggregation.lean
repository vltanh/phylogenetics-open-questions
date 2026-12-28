import Fragmentation.Histories

open scoped BigOperators

/-!
Finite weighted compression. The statements are algebraic over arbitrary real
branch coefficients; no stochastic limit, matrix exponential, or likelihood
identity is assumed. `Shape.hist_next` is the combinatorial input.
-/
namespace Fragmentation

@[simp] theorem sumR_nil {α : Type*} (f : α → ℝ) : sumR [] f = 0 := rfl
@[simp] theorem sumR_cons {α : Type*} (x : α) (xs : List α) (f : α → ℝ) :
    sumR (x :: xs) f = f x + sumR xs f := rfl

theorem sumR_congr {α : Type*} (xs : List α) (f g : α → ℝ)
    (h : ∀ x ∈ xs, f x = g x) : sumR xs f = sumR xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [sumR_cons]
      rw [h x (by simp), ih (by intro y hy; exact h y (by simp [hy]))]

@[simp] theorem sumR_append {α : Type*} (xs ys : List α) (f : α → ℝ) :
    sumR (xs ++ ys) f = sumR xs f + sumR ys f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

@[simp] theorem sumR_map {α β : Type*} (xs : List α) (g : α → β) (f : β → ℝ) :
    sumR (xs.map g) f = sumR xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

@[simp] theorem sumR_mul_left {α : Type*} (xs : List α) (a : ℝ) (f : α → ℝ) :
    sumR xs (fun x => a * f x) = a * sumR xs f := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

@[simp] theorem sumR_mul_right {α : Type*} (xs : List α) (a : ℝ) (f : α → ℝ) :
    sumR xs (fun x => f x * a) = sumR xs f * a := by
  simpa [mul_comm] using sumR_mul_left xs a f

@[simp] theorem sumR_natCast {α : Type*} (xs : List α) (f : α → ℕ) :
    sumR xs (fun x => (f x : ℝ)) = ((xs.map f).sum : ℝ) := by
  induction xs with
  | nil => simp [sumR]
  | cons x xs ih => simp [ih]

@[simp] theorem counts_nil : counts [] = [] := rfl
@[simp] theorem counts_cons (t : Shape) (F : Forest) :
    counts (t :: F) = t.size :: counts F := rfl
@[simp] theorem weight_nil : weight [] = 1 := rfl
@[simp] theorem weight_cons (t : Shape) (F : Forest) :
    weight (t :: F) = (t.hist : ℝ) * weight F := rfl

/-- The weighted contribution of steps inside one component. -/
theorem component_step (t : Shape) (r : Counts) (a : ℝ) (f : Counts → ℝ) :
    sumR t.next (fun u => (u.hist : ℝ) * a * f (u.size :: r)) =
      if 1 < t.size then (t.hist : ℝ) * a * f ((t.size - 1) :: r) else 0 := by
  by_cases ht : t = .tip
  · subst t
    simp [Shape.next, Shape.size]
  · have hs : 1 < t.size := by
      have hp := Shape.size_pos t
      have hn : t.size ≠ 1 := by
        intro he
        exact ht ((Shape.size_eq_one_iff t).mp he)
      omega
    rw [if_pos hs]
    calc
      _ = sumR t.next (fun u =>
          (u.hist : ℝ) * (a * f ((t.size - 1) :: r))) := by
        apply sumR_congr
        intro u hu
        have hn := Shape.next_size hu
        have he : u.size = t.size - 1 := by omega
        rw [he]
        ring
      _ = sumR t.next (fun u => (u.hist : ℝ)) *
          (a * f ((t.size - 1) :: r)) := by rw [sumR_mul_right]
      _ = _ := by rw [sumR_natCast, Shape.hist_next t ht]; ring

/-- The exact weighted one-step intertwining, including all tree shapes. -/
theorem fineStep_lift (f : Counts → ℝ) (F : Forest) :
    fineStep (lift f) F = lift (coarseStep f) F := by
  induction F generalizing f with
  | nil => simp [fineStep, coarseStep, nextForest, nextCounts, lift]
  | cons t F ih =>
      have hh := component_step t (counts F) (weight F) f
      have htail :
          sumR (nextForest F) (fun H => lift f (t :: H)) =
            (t.hist : ℝ) * fineStep (lift (fun r => f (t.size :: r))) F := by
        simp only [lift, weight_cons, counts_cons, fineStep]
        simp only [mul_assoc, sumR_mul_left]
        rfl
      simp only [fineStep, nextForest, sumR_append, sumR_map]
      change sumR t.next (fun u => (u.hist : ℝ) * weight F * f (u.size :: counts F)) +
        sumR (nextForest F) (fun H => lift f (t :: H)) = _
      rw [hh, htail, ih]
      simp only [lift, counts_cons, weight_cons, coarseStep, nextCounts,
        sumR_append, sumR_map]
      split_ifs <;> simp only [sumR_cons, sumR_nil, add_zero, zero_add] <;> ring

/-- Paper Theorem 2: all finite ordered-history transfers commute with compression. -/
theorem finite_history_transfer (d : ℕ) (f : Counts → ℝ) :
    fineIter d (lift f) = lift (coarseIter d f) := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [fineIter, coarseIter, ih]
      funext F
      exact fineStep_lift _ F

/-- Paper Theorem 3: finite-time branch transfer for arbitrary scalar history weights. -/
theorem branch_transfer (N : ℕ) (c : Counts → ℕ → ℝ) (f : Counts → ℝ) :
    fineBranch N c (lift f) = lift (coarseBranch N c f) := by
  funext F
  simp only [fineBranch, lift, coarseBranch, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  rw [finite_history_transfer]
  simp only [lift]
  ring

/-- Paper Proposition 8: the completion-history weighting is forced by unit
    compatible-decrement transfer and normalization at a completed component. -/
theorem history_weight_unique (w : Shape → ℝ) (hbase : w .tip = 1)
    (hstep : ∀ t : Shape, t ≠ .tip → sumR t.next w = w t) (t : Shape) :
    w t = (t.hist : ℝ) := by
  have aux : ∀ n : ℕ, ∀ u : Shape, u.rank = n → w u = (u.hist : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro u hu
        by_cases ht : u = .tip
        · subst u
          simpa using hbase
        · calc
            w u = sumR u.next w := (hstep u ht).symm
            _ = sumR u.next (fun v => (v.hist : ℝ)) := by
              apply sumR_congr
              intro v hv
              have hr := Shape.next_rank hv
              exact ih v.rank (by omega) v rfl
            _ = (u.hist : ℝ) := by
              rw [sumR_natCast, Shape.hist_next u ht]
  exact aux t.rank t rfl

end Fragmentation
