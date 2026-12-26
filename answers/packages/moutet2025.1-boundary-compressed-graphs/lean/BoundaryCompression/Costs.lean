import BoundaryCompression.Defs

namespace BoundaryCompression

theorem step_idempotent (s : Bool × ℕ) (e : Event) :
    step (step s e) e = step s e := by
  rcases s with ⟨active, n⟩
  cases e <;> cases active <;> simp [step]

theorem scan_append (s : Bool × ℕ) (xs ys : List Event) :
    scan s (xs ++ ys) = scan (scan s xs) ys := by
  simp only [scan, List.foldl_append]

theorem scan_replicate_succ (s : Bool × ℕ) (e : Event) (n : ℕ) :
    scan s (List.replicate (n + 1) e) = step s e := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change scan (step s e) (List.replicate (n + 1) e) = step s e
    rw [ih, step_idempotent]

theorem scan_replicate_pos (s : Bool × ℕ) (e : Event) (n : ℕ) (hn : 0 < n) :
    scan s (List.replicate n e) = step s e := by
  cases n with
  | zero => omega
  | succ n => exact scan_replicate_succ s e n

/-- The scan skips parent-absent columns, so this is the actual deletion-run cost. -/
theorem scan_stutter (s : Bool × ℕ) (xs : List (Event × ℕ)) (h : PositiveWidths xs) :
    scan s (stutter xs) = scan s (xs.map Prod.fst) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨e, n⟩
    have hn : 0 < n := h (e, n) (by simp)
    have ht : PositiveWidths xs := by
      intro x hx
      exact h x (by simp only [List.mem_cons]; exact Or.inr hx)
    change scan s (List.replicate n e ++ stutter xs) = scan s (e :: xs.map Prod.fst)
    calc
      scan s (List.replicate n e ++ stutter xs) =
          scan (scan s (List.replicate n e)) (stutter xs) := scan_append s _ _
      _ = scan (step s e) (stutter xs) := by rw [scan_replicate_pos s e n hn]
      _ = scan (step s e) (xs.map Prod.fst) := ih (step s e) ht
      _ = scan s (e :: xs.map Prod.fst) := rfl

theorem events_stutter (xs : List (Event × ℕ)) (h : PositiveWidths xs) :
    events (stutter xs) = events (xs.map Prod.fst) := by
  exact congrArg Prod.snd (scan_stutter (false, 0) xs h)

open scoped BigOperators

/-- Sum the literal event identity over any finite edge set. -/
theorem deletion_cost_stutter {E : Type*} [DecidableEq E] (edges : Finset E)
    (words : E → List (Event × ℕ))
    (h : ∀ e ∈ edges, PositiveWidths (words e)) :
    (∑ e ∈ edges, events (stutter (words e))) =
      ∑ e ∈ edges, events ((words e).map Prod.fst) := by
  apply Finset.sum_congr rfl
  intro e he
  exact events_stutter (words e) (h e he)

/-- The arithmetic part of the vertex storage bound, with b=0 included. -/
theorem vertex_storage_bound (n b q : ℕ) (hq : q ≤ b + 1) :
    n * (q + 2) ≤ n * (b + 3) := by
  exact Nat.mul_le_mul_left n (by omega)

end BoundaryCompression
