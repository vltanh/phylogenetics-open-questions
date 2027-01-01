module

public import EditRadius.Stitch
public import EditRadius.Logging

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem assemble {q n r i : ℕ} {U A : Fin q → Word} {J : Finset Start}
    {W X T L : Word} {ss : List Slot} {xs : List ℕ} (t : Track X T n)
    (d : Descriptors W r J ss U A) (hp : placed W r J i ss xs)
    (h : X = L ++ inst W i ss xs) (pieces : witnessed t W r J L i ss xs) :
    ∃ b : Fin q → ℕ, ∀ c : Fin q → ℕ, (∀ k : Fin q, k.val < ss.length → c k = b k) →
      SplitAt U A c (initial q ss.length) (inst W i ss xs) (T.drop (t.f L.length))
        (draw W r J (extendCounts c) i ss xs) (n-t.u L.length) := by
  sorry

end EditRadius
