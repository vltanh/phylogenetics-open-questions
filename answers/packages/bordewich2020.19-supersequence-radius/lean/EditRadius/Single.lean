module

public import EditRadius.Piece
public import EditRadius.Index

@[expose] public noncomputable section

namespace EditRadius

open Finset

theorem one_piece {q n r : ℕ} {U A : Fin q → Word} {i : Fin q} {J : Finset Start}
    {W X T P R : Word} {s : Slot} (t : Track X T n) (h : X = P ++ s.value ++ R)
    (hu : U i = periodAt W r J i.val s) (ha : A i = valueAt J i.val s)
    (cut : freeAt J i.val s → Carve t P s.value R (motif W r s.address)) :
    ∃ d : ℕ, ∀ c : Fin q → ℕ, c i = d →
      SplitAt U A c {i} s.value (sl T (t.f P.length) (t.f (P.length + s.value.length)))
        (pureSlot W r J i.val s d) (t.u (P.length+s.value.length)-t.u P.length) := by
  sorry

end EditRadius
