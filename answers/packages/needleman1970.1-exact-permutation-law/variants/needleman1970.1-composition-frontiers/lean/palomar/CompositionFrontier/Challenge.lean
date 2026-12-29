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

theorem count_correct (alphabet : List A) (step : S → A → S)
    (accept : S → ℕ) (n : ℕ) (s : S) :
    count alphabet step accept n s =
      total (words alphabet n) (fun w => accept (run step s w)) := by
  sorry

theorem both_counts (alpha : List A) (beta : List B)
    (step : List A → S → B → S) (start : List A → S)
    (valid : List A → ℕ) (accept : S → ℕ) (m n : ℕ) :
    total (words alpha m)
        (fun x => valid x * count beta (step x) accept n (start x)) =
      total (words alpha m)
        (fun x => total (words beta n)
          (fun y => valid x * accept (run (step x) (start x) y))) := by
  sorry

theorem cell_bounds (d u l w M : ℤ)
    (hdu : d ≤ u) (hu : u ≤ d + M) (hdl : d ≤ l)
    (hM : 0 ≤ M) (hw : w ≤ M) :
    u ≤ max (max u l) (d+w) ∧
    l ≤ max (max u l) (d+w) ∧
    max (max u l) (d+w) ≤ l+M := by
  sorry

theorem clip_gap (d o h : ℤ) (hd : 0 ≤ d) (ho : 0 ≤ o) :
    max d (max 0 h - o) = max d (h-o) := by
  sorry

theorem clip_memory (e h p : ℤ) (he : 0 ≤ e) :
    max 0 (max (max 0 h - e) p) = max 0 (max (h-e) p) := by
  sorry

end CompositionFrontierChallenge
