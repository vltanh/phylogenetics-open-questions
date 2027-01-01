module

public import EditRadius.Slices

@[expose] public noncomputable section

namespace EditRadius

open Finset

structure Track (X T : Word) (n : ℕ) where
  f : ℕ → ℕ
  u : ℕ → ℕ
  lim : ∀ i, i ≤ X.length → f i ≤ T.length ∧ u i ≤ n
  left : ∀ i, i ≤ X.length → Path (u i) (X.take i) (T.take (f i))
  right : ∀ i, i ≤ X.length → Path (n - u i) (X.drop i) (T.drop (f i))
  between : ∀ i j, i ≤ j → j ≤ X.length →
    f i ≤ f j ∧ u i ≤ u j ∧ Path (u j - u i) (sl X i j) (sl T (f i) (f j))

theorem path_track {X T : Word} {n : ℕ} (h : Path n X T) : Nonempty (Track X T n) := by
  sorry

theorem Track.band {X T : Word} {n i : ℕ} (a : Track X T n) (hi : i ≤ X.length) :
    i ≤ a.f i + n ∧ a.f i ≤ i + n := by
  sorry

end EditRadius
