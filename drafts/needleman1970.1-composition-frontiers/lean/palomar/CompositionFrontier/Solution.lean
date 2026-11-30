import Mathlib

namespace CompositionFrontierChallenge

variable {A B S : Type*}

def total {X : Type*} : List X → (X → ℕ) → ℕ
  | [], _ => 0
  | x :: xs, f => f x + total xs f

def words (alphabet : List A) : ℕ → List (List A)
  | 0 => [[]]
  | n+1 => alphabet.flatMap (fun a => (words alphabet n).map (List.cons a))

def run (step : S → A → S) (s : S) : List A → S
  | [] => s
  | a :: w => run step (step s a) w

def count (alphabet : List A) (step : S → A → S) (accept : S → ℕ) :
    ℕ → S → ℕ
  | 0, s => accept s
  | n+1, s => total alphabet (fun a => count alphabet step accept n (step s a))

theorem total_append {X : Type*} (xs ys : List X) (f : X → ℕ) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih, Nat.add_assoc]

theorem total_map {X Y : Type*} (xs : List X) (g : X → Y) (f : Y → ℕ) :
    total (xs.map g) f = total xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total, ih]

theorem total_flatMap {X Y : Type*} (xs : List X) (g : X → List Y) (f : Y → ℕ) :
    total (xs.flatMap g) f = total xs (fun x => total (g x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, total_append, total, ih]

theorem count_correct (alphabet : List A) (step : S → A → S)
    (accept : S → ℕ) (n : ℕ) (s : S) :
    count alphabet step accept n s =
      total (words alphabet n) (fun w => accept (run step s w)) := by
  induction n generalizing s with
  | zero => simp [count, words, total, run]
  | succ n ih =>
    simp only [count, words, total_flatMap, total_map]
    apply congrArg (fun f => total alphabet f)
    funext a
    exact ih (step s a)

theorem both_counts (alpha : List A) (beta : List B)
    (step : List A → S → B → S) (start : List A → S)
    (valid : List A → ℕ) (accept : S → ℕ) (m n : ℕ) :
    total (words alpha m)
        (fun x => valid x * count beta (step x) accept n (start x)) =
      total (words alpha m)
        (fun x => total (words beta n)
          (fun y => valid x * accept (run (step x) (start x) y))) := by
  have factor (c : ℕ) (xs : List (List B)) (f : List B → ℕ) :
      c * total xs f = total xs (fun y => c * f y) := by
    induction xs with
    | nil => simp [total]
    | cons x xs ih => simp [total, Nat.mul_add, ih]
  apply congrArg (fun f => total (words alpha m) f)
  funext x
  rw [count_correct, factor]

theorem cell_bounds (d u l w M : ℤ)
    (hdu : d ≤ u) (hu : u ≤ d + M) (hdl : d ≤ l)
    (hM : 0 ≤ M) (hw : w ≤ M) :
    u ≤ max (max u l) (d+w) ∧
    l ≤ max (max u l) (d+w) ∧
    max (max u l) (d+w) ≤ l+M := by
  refine ⟨le_trans (le_max_left u l) (le_max_left _ _),
    le_trans (le_max_right u l) (le_max_left _ _), ?_⟩
  exact max_le (max_le (by omega) (by omega)) (by omega)

theorem clip_gap (d o h : ℤ) (hd : 0 ≤ d) (ho : 0 ≤ o) :
    max d (max 0 h - o) = max d (h-o) := by
  by_cases hh : 0 ≤ h
  · rw [max_eq_right hh]
  · have hn : h ≤ 0 := by omega
    rw [max_eq_left hn]
    have h₁ : 0-o ≤ d := by omega
    have h₂ : h-o ≤ d := by omega
    rw [max_eq_left h₁, max_eq_left h₂]

theorem clip_memory (e h p : ℤ) (he : 0 ≤ e) :
    max 0 (max (max 0 h - e) p) = max 0 (max (h-e) p) := by
  by_cases hh : 0 ≤ h
  · rw [max_eq_right hh]
  · have hn : h ≤ 0 := by omega
    rw [max_eq_left hn]
    have h₁ : 0-e ≤ 0 := by omega
    have h₂ : h-e ≤ 0 := by omega
    calc
      max 0 (max (0-e) p) = max (max 0 (0-e)) p := (max_assoc _ _ _).symm
      _ = max 0 p := by rw [max_eq_left h₁]
      _ = max (max 0 (h-e)) p := by rw [max_eq_left h₂]
      _ = max 0 (max (h-e) p) := max_assoc _ _ _

end CompositionFrontierChallenge
