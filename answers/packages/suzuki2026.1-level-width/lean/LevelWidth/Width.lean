module

public import LevelWidth.WidthDefs

set_option autoImplicit false

@[expose] public section

namespace LevelWidthProof

open LevelWidth

private theorem append_bound {x y z h : ℤ} {l r : List ℤ}
    (f : Bounded h y x l) (g : Bounded h z y r) : Bounded h z x (l ++ r) := by
  induction l generalizing x with
  | nil =>
    rw [Bounded] at f
    rw [List.nil_append, f.2.2]
    exact g
  | cons a l ih =>
    rw [Bounded] at f
    rw [List.cons_append, Bounded]
    exact ⟨f.1,f.2.1,ih f.2.2⟩

private theorem loop_bound {x h : ℤ} {l : List ℤ} (f : Bounded h x x l)
    (n : ℕ) : Bounded h x x (repeatWord l n) := by
  induction n with
  | zero =>
    cases l <;> simp only [Bounded, repeatWord] at * <;> exact ⟨f.1,f.2.1,trivial⟩
  | succ n ih => exact append_bound f ih

private theorem select_bound (k : ℕ) (q h : ℤ) (pos : 0 ≤ q) (room : q + 2 ≤ h) :
    Bounded h (q + 1) q (selector k) := by
  rw [selector, Bounded]
  refine ⟨pos, by omega, append_bound (loop_bound (x := q + 1) ?_ k) ?_⟩ <;>
    simp only [Bounded] <;> omega

private theorem rail_bound (k : ℕ) (sizes : List ℕ) (x : ℤ) (pos : 0 ≤ x) :
    Bounded (x + 4) x x (jobs k sizes) := by
  induction sizes with
  | nil => simp only [jobs, Bounded]; exact ⟨pos, by omega, trivial⟩
  | cons n tail ih =>
    rw [jobs]
    refine append_bound (select_bound k x _ pos (by omega)) ?_
    have unit : Bounded (x + 4) (x + 1) (x + 1) stage := by
      simp only [stage, Bounded]
      omega
    refine append_bound (loop_bound unit n) (append_bound
      (select_bound k (x + 1) _ (by omega) (by omega)) ?_)
    rw [Bounded, Bounded, show x + 1 + 1 + -1 + -1 = x by omega]
    exact ⟨by omega, by omega, by omega, by omega, ih⟩

private theorem start_bound (n : ℕ) (x h : ℤ) (lo : 0 ≤ x) (hi : x + n ≤ h) :
    Bounded h (x + n) x (List.replicate n 1) := by
  induction n generalizing x with
  | zero => simp only [List.replicate_zero, Bounded, Nat.cast_zero]; omega
  | succ n ih =>
    rw [List.replicate_succ, Bounded, show x + ((n + 1 : ℕ) : ℤ) = (x + 1) + n by omega]
    exact ⟨lo,by omega,ih _ (by omega) (by omega)⟩

private theorem end_bound (n : ℕ) (h : ℤ) (hi : n ≤ h) :
    Bounded h 0 n (List.replicate n (-1)) := by
  induction n with
  | zero => simp only [List.replicate_zero, Bounded, Nat.cast_zero]; exact ⟨le_rfl,by omega,trivial⟩
  | succ n ih =>
    rw [List.replicate_succ, Bounded, show ((n + 1 : ℕ) : ℤ) + -1 = n by omega]
    exact ⟨by omega,hi,ih (by omega)⟩

theorem cutwidth_trace (extra : ℕ) (sizes : List ℕ) :
    Bounded (2 * (extra + 2) + 4) 0 0 (schedule extra sizes) := by
  rw [schedule, Bounded]
  refine ⟨le_rfl,by omega,append_bound (start_bound _ _ _ (by omega) (by omega)) ?_⟩
  have a := rail_bound extra sizes ((2 * extra + 4 : ℕ) : ℤ) (by omega)
  rw [show (0 : ℤ) + 2 + ((2 * extra + 2 : ℕ) : ℤ) = ((2 * extra + 4 : ℕ) : ℤ) by omega,
      show 2 * ((extra : ℤ) + 2) + 4 = ((2 * extra + 4 : ℕ) : ℤ) + 4 by omega]
  exact append_bound a (end_bound _ _ (by omega))

end LevelWidthProof
