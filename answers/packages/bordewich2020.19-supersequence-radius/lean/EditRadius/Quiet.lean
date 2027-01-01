module

public import EditRadius.Schedule

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem Track.quiet {X T : Word} {n : ℕ} (a : Track X T n) (b : ℕ → ℕ)
    (m : ℕ) (hm : n < m) (hb : ∀ i < m, b i ≤ b (i+1)) (he : b m ≤ X.length) :
    ∃ j < m, a.u (b j) = a.u (b (j+1)) := by
  sorry

theorem Track.exact_span {X T : Word} {n i j : ℕ} (a : Track X T n)
    (h : i ≤ j) (hj : j ≤ X.length) (he : a.u i = a.u j) :
    sl X i j = sl T (a.f i) (a.f j) ∧
    ∀ k, i ≤ k → k ≤ j → a.f k + i = a.f i + k := by
  sorry

theorem change_letter {s t T : Word} {a n : ℕ} (b : ℕ) (h : Path n (s ++ a::t) T)
    (miss : ∀ i, i ≤ s.length+n → s.length ≤ i+n → T[i]? ≠ some a) :
    Path n (s ++ b::t) T := by
  sorry

end EditRadius
